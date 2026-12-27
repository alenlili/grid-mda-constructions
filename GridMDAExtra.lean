import GridMDA

/-!
Supplement to GridMDA. Section 1 relates the two fault quantifiers.
Section 2 proves the counting inequality (4). Section 3 constructs the
two-coordinate table and separates columns up to relabelling.
-/
namespace GridMDA.Extension

variable {G : Graph} {v : G.B → Nat} {u : G.W → Nat} {R : Type}
  {n d k m p q h : Nat}

private theorem fitList {A : Type} (f : Fin k → A) (inj : Function.Injective f)
    (l : List A) (all : ∀ i, f i ∈ l) : k ≤ l.length := by
  classical
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have h := ih (fun i => f i.succ) (fun _ _ e => Fin.succ_inj.mp (inj e))
      (l.erase (f 0)) (fun i =>
        (List.mem_erase_of_ne (fun e => Fin.succ_ne_zero i (inj e))).mpr (all _))
    rw [List.length_erase_of_mem (all 0)] at h
    have := List.length_pos_of_mem (all 0)
    omega

private theorem size_le (f : Fin k → Fin n) (inj : Function.Injective f) : k ≤ n := by
  simpa using fitList (fun i => (f i).val) (fun _ _ e => inj (Fin.ext e))
    (List.range n) (fun i => List.mem_range.mpr (f i).isLt)

private theorem prepend {A : Type} {f : Fin k → A} {a : A}
    (inj : Function.Injective f) (new : ∀ i, a ≠ f i) :
    Function.Injective (Fin.cases (motive:=fun _ => A) a f) := by
  intro i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  · exact fun _ => rfl
  · exact fun h => False.elim (new y h)
  · exact fun h => False.elim (new x h.symm)
  · exact fun h => congrArg Fin.succ (inj h)

private theorem onto_self {f : Fin n → Fin n} (inj : Function.Injective f)
    (a : Fin n) : ∃ i, f i = a := by
  apply Classical.byContradiction
  intro miss
  have h := size_le _ (prepend (a:=a) inj (fun i e => miss ⟨i,e.symm⟩))
  omega

private theorem pack_inj {a b : Nat} (hb : 0 < b) :
    Function.Injective (@pack a b) := by
  intro x y e
  simpa using congrArg (unpair hb) e

private theorem unpack_inj {a b : Nat} (hb : 0 < b) :
    Function.Injective (@unpair a b hb) := by
  intro i j e
  simpa using congrArg pack e

/-! ## 1. Exactly d distinct faults versus at most d entries -/

/-- The set of faults is enumerated without repetitions. -/
def DetectsExactly (M : Table G v u R) (d : Nat) :=
  ∀ F : Fin d → Interaction G v u, Function.Injective F →
    ∀ T, (∀ r, Hit M r T → ∃ i, Hit M r (F i)) ↔ ∃ i, F i = T

private theorem dedup {A : Type} (f : Fin k → A) :
    ∃ j ≤ k, ∃ g : Fin j → A, Function.Injective g ∧
      ∀ a, (∃ i, f i = a) ↔ ∃ i, g i = a := by
  classical
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,f,fun i => Fin.elim0 i,fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨j,hj,g,inj,eq⟩ := ih (fun i => f i.succ)
    by_cases seen : ∃ i, g i = f 0
    · refine ⟨j,by omega,g,inj,fun a => ⟨?_,?_⟩⟩
      · rintro ⟨i,rfl⟩
        exact Fin.cases seen (fun l => (eq _).mp ⟨l,rfl⟩) i
      · intro h
        obtain ⟨i,hi⟩ := (eq a).mpr h
        exact ⟨i.succ,hi⟩
    · let g' : Fin (j+1) → A := Fin.cases (f 0) g
      refine ⟨j+1,by omega,g',prepend inj (fun i e => seen ⟨i,e.symm⟩),
        fun a => ⟨?_,?_⟩⟩
      · rintro ⟨i,rfl⟩
        refine Fin.cases ⟨0,rfl⟩ (fun l => ?_) i
        obtain ⟨x,hx⟩ := (eq (f l.succ)).mp ⟨l,rfl⟩
        exact ⟨x.succ,hx⟩
      · rintro ⟨i,rfl⟩
        refine Fin.cases ⟨0,rfl⟩ (fun l => ?_) i
        obtain ⟨x,hx⟩ := (eq (g l)).mpr ⟨l,rfl⟩
        exact ⟨x.succ,hx⟩

private theorem pad {A : Type} (pool : Fin (d+1) → A) (hp : Function.Injective pool)
    (T : A) (f : Fin k → A) (hf : Function.Injective f) (miss : ∀ i, f i ≠ T)
    (left : Nat) (len : k+left = d) :
    ∃ g : Fin d → A, Function.Injective g ∧ (∀ i, g i ≠ T) ∧ ∀ i, ∃ j, g j = f i := by
  classical
  induction left generalizing k with
  | zero =>
    have e : k = d := len
    subst k
    exact ⟨f,hf,miss,fun i => ⟨i,rfl⟩⟩
  | succ left ih =>
    let used : Fin (k+1) → A := Fin.cases T f
    have fresh : ∃ i, ∀ j, pool i ≠ used j := by
      apply Classical.byContradiction
      intro bad
      have hit (i) : ∃ j, pool i = used j :=
        Classical.byContradiction (fun no => bad ⟨i,fun j h => no ⟨j,h⟩⟩)
      let ix i := Classical.choose (hit i)
      have spec (i) : pool i = used (ix i) := Classical.choose_spec (hit i)
      have h := size_le ix (fun i j e =>
        hp ((spec i).trans ((congrArg used e).trans (spec j).symm)))
      omega
    obtain ⟨i,hi⟩ := fresh
    let f' : Fin (k+1) → A := Fin.cases (pool i) f
    obtain ⟨g,hg,safe,ext⟩ := ih f' (prepend hf (fun j => hi j.succ))
      (Fin.cases (hi 0) miss) (by omega)
    exact ⟨g,hg,safe,fun j => ext j.succ⟩

/-- More than d legal interactions suffice. Duplicates are removed before
padding, and the additional elements are chosen away from the target. -/
theorem exact_iff {M : Table G v u R} (pool : Fin (d+1) → Interaction G v u)
    (hp : Function.Injective pool) : DetectsExactly M d ↔ Detects M d := by
  constructor
  · intro h k hk F T
    refine ⟨?_,?_⟩
    · intro all
      apply Classical.byContradiction
      intro no
      obtain ⟨j,hj,g,inj,eq⟩ := dedup F
      have safe : ∀ i, g i ≠ T := fun i e => no ((eq T).mpr ⟨i,e⟩)
      obtain ⟨l,hl,avoid,ext⟩ := pad pool hp T g inj safe (d-j) (by omega)
      have cover : ∀ r, Hit M r T → ∃ i, Hit M r (l i) := by
        intro r hr
        obtain ⟨i,hi⟩ := all r hr
        obtain ⟨a,ha⟩ := (eq (F i)).mp ⟨i,rfl⟩
        obtain ⟨b,hb⟩ := ext a
        exact ⟨b,by rw [hb,ha]; exact hi⟩
      obtain ⟨i,hi⟩ := (h l hl T).mp cover
      exact avoid i hi
    · rintro ⟨i,hi⟩ r hr
      exact ⟨i,by rw [hi]; exact hr⟩
  · exact fun h F _ => h d (Nat.le_refl _) F

theorem exact_iff_edge {M : Table G v u R} (e : G.E)
    (h : d < v (G.b e) * u (G.w e)) : DetectsExactly M d ↔ Detects M d := by
  have hw : 0 < u (G.w e) := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  let pool (i : Fin (d+1)) : Interaction G v u :=
    ⟨e,unpair hw (⟨i.val,by omega⟩ : Fin (v (G.b e)*u (G.w e)))⟩
  apply exact_iff pool
  intro i j eq
  have ee := eq_of_heq (Sigma.mk.inj eq).2
  have hval := congrArg Fin.val (unpack_inj hw ee)
  exact Fin.ext hval

/-! ## 2. Saturated edges and the size bound -/

/-- On a saturated edge no interaction can have more than d+1 different
supporting rows. Fill all slots using the general lower-bound witnesses. -/
theorem support_bound (edges : OtherEdge G) {M : Table G v u (Fin n)}
    (det : Detects M d) (e : G.E)
    (sat : n = (d+1) * (v (G.b e) * u (G.w e)))
    (z : Pair G v u e) (f : Fin k → Fin n) (inj : Function.Injective f)
    (hit : ∀ i, M.atEdge (f i) e = z) : k ≤ d+1 := by
  classical
  subst n
  let a := v (G.b e)
  let c := u (G.w e)
  have hc : 0 < c := z.2.pos
  have prod : 0 < a*c := Nat.mul_pos z.1.pos hc
  obtain ⟨g,ng⟩ := edges e
  have many (j : Fin (a*c)) := manyRows det ⟨e,unpair hc j⟩ g ng (d+1) (Nat.le_refl _)
  let rows j := Classical.choose (many j)
  have spec (j) : Function.Injective (rows j) ∧ ∀ i, M.atEdge (rows j i) e = unpair hc j :=
    Classical.choose_spec (many j)
  let N := (d+1)*(a*c)
  let read (s : Fin (d+1) × Fin (a*c)) := rows s.2 s.1
  have unique : Function.Injective read := by
    rintro ⟨i,b⟩ ⟨j,w⟩ eq
    change rows b i = rows w j at eq
    have hz := (spec b).2 i
    rw [eq,(spec w).2] at hz
    have : w = b := unpack_inj hc hz
    subst w
    exact Prod.ext ((spec b).1 eq) rfl
  let all (s : Fin N) := read (unpair prod s)
  have onto := onto_self (f:=all) (fun _ _ h => unpack_inj prod (unique h))
  let code (i : Fin k) := unpair (a:=d+1) prod (Classical.choose (onto (f i)))
  have decode (i : Fin k) : rows (code i).2 (code i).1 = f i :=
    Classical.choose_spec (onto (f i))
  have same (i : Fin k) : unpair hc (code i).2 = z := by
    rw [← (spec (code i).2).2 (code i).1, decode, hit]
  apply size_le (fun i => (code i).1)
  intro i j h
  have hc' : code i = code j := Prod.ext h (unpack_inj hc ((same i).trans (same j).symm))
  exact inj ((decode i).symm.trans ((congrArg read hc').trans (decode j)))

/-- With one other interaction already forbidden, at least d different
rows through T remain. Re-use its edge to exclude earlier witnesses. -/
private theorem escape {M : Table G v u R} (det : Detects M d)
    (T U : Interaction G v u) (diff : U.1 ≠ T.1) (k : Nat) (hk : k ≤ d) :
    ∃ f : Fin k → R, Function.Injective f ∧
      (∀ i, Hit M (f i) T) ∧ (∀ i, ¬ Hit M (f i) U) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,inj,hit,avoid⟩ := ih (by omega)
    let F : Fin (k+1) → Interaction G v u :=
      Fin.cases U (fun i => ⟨U.1,M.atEdge (f i) U.1⟩)
    have new : ∃ r, Hit M r T ∧ ∀ i, ¬ Hit M r (F i) := by
      apply Classical.byContradiction
      intro bad
      have cover : ∀ r, Hit M r T → ∃ i, Hit M r (F i) := by
        intro r hr
        exact Classical.byContradiction (fun no => bad ⟨r,hr,fun i h => no ⟨i,h⟩⟩)
      obtain ⟨i,hi⟩ := (det _ hk F T).mp cover
      have he : ∀ i, (F i).1 = U.1 := Fin.cases rfl (fun _ => rfl)
      exact diff ((he i).symm.trans (congrArg Sigma.fst hi))
    obtain ⟨r,hr,safe⟩ := new
    have fresh : ∀ i, r ≠ f i := fun i eq =>
      safe i.succ (congrArg (fun s => M.atEdge s U.1) eq)
    exact ⟨Fin.cases r f,prepend inj fresh,Fin.cases hr hit,Fin.cases (safe 0) avoid⟩

theorem unique_agreement (edges : OtherEdge G) {M : Table G v u (Fin n)}
    (det : Detects M d) (e g : G.E) (diff : g ≠ e)
    (sat : n = (d+1) * (v (G.b e) * u (G.w e))) (r s : Fin n)
    (he : M.atEdge s e = M.atEdge r e) (hg : M.atEdge s g = M.atEdge r g) : r = s := by
  apply Classical.byContradiction
  intro ne
  let T : Interaction G v u := ⟨e,M.atEdge r e⟩
  let U : Interaction G v u := ⟨g,M.atEdge r g⟩
  obtain ⟨f,inj,hit,avoid⟩ := escape det T U diff d (Nat.le_refl _)
  have free (x : Fin n) (hx : Hit M x U) : ∀ i, x ≠ f i :=
    fun i h => avoid i (h ▸ hx)
  let f' : Fin (d+1) → Fin n := Fin.cases s f
  have inj' : Function.Injective f' := prepend inj (free s hg)
  let f'' : Fin (d+2) → Fin n := Fin.cases r f'
  have inj'' : Function.Injective f'' := prepend inj' (Fin.cases ne (free r rfl))
  have hits : ∀ i, M.atEdge (f'' i) e = M.atEdge r e :=
    Fin.cases rfl (Fin.cases he hit)
  have := support_bound edges det e sat _ f'' inj'' hits
  omega

/-- Equation (4). The enumeration may be any injective subfamily of
maximum-product edges, in particular a listing of the whole family. -/
theorem edge_bound (edges : OtherEdge G) {M : Table G v u (Fin n)}
    (det : Detects M d) {W : Nat} (pos : 0 < W) (hn : n = (d+1)*W)
    (E : Fin k → G.E) (distinct : Function.Injective E)
    (maximal : ∀ i, v (G.b (E i)) * u (G.w (E i)) = W) :
    d*k ≤ (d+1)*W-1 := by
  classical
  by_cases hd : 0 < d
  · have np : 0 < n := hn.symm ▸ Nat.mul_pos (Nat.succ_pos d) pos
    let r : Fin n := ⟨0,np⟩
    have mates (i : Fin k) : ∃ f : Fin d → Fin n, Function.Injective f ∧
        (∀ j, M.atEdge (f j) (E i) = M.atEdge r (E i)) ∧ ∀ j, r ≠ f j := by
      obtain ⟨g,ng⟩ := edges (E i)
      obtain ⟨f,inj,hit,avoid⟩ := escape det ⟨E i,M.atEdge r (E i)⟩
        ⟨g,M.atEdge r g⟩ ng d (Nat.le_refl _)
      exact ⟨f,inj,hit,fun j e => avoid j (congrArg (fun s => M.atEdge s g) e.symm)⟩
    let pick i := Classical.choose (mates i)
    have spec (i) : Function.Injective (pick i) ∧
        (∀ j, M.atEdge (pick i j) (E i) = M.atEdge r (E i)) ∧ ∀ j, r ≠ pick i j :=
      Classical.choose_spec (mates i)
    let get (z : Fin k × Fin d) := pick z.1 z.2
    have inj : Function.Injective get := by
      rintro ⟨i,a⟩ ⟨j,b⟩ eq
      change pick i a = pick j b at eq
      by_cases same : i = j
      · subst j
        exact Prod.ext rfl ((spec i).1 eq)
      · have eg : E j ≠ E i := fun h => same (distinct h.symm)
        have sat : n = (d+1) * (v (G.b (E i)) * u (G.w (E i))) := by rw [maximal,hn]
        have he := (spec i).2.1 a
        rw [eq] at he
        exact False.elim ((spec j).2.2 b
          (unique_agreement edges det _ _ eg sat r (pick j b) he ((spec j).2.1 b)))
    let read (s : Fin (k*d)) := get (unpair hd s)
    have hi : Function.Injective read := fun _ _ eq => unpack_inj hd (inj eq)
    have fresh : ∀ s, r ≠ read s := fun s => (spec (unpair hd s).1).2.2 (unpair hd s).2
    have bound := size_le _ (prepend hi fresh)
    rw [Nat.mul_comm d k]
    omega
  · rw [show d = 0 by omega, Nat.zero_mul]
    omega

/-! ## 3. Theorem B -/
namespace Twin
open Grid

variable [NeZero h]

/-- Residue arithmetic is on Fin h throughout the second coordinate. -/
def Nonsquare (κ : Fin h) := ∀ x : Fin h, x*x ≠ κ

/-- A finite squaring map identifying 1 and -1 misses a value. -/
theorem nonsquare_exists (big : 2 < h) : ∃ κ : Fin h, Nonsquare κ := by
  apply Classical.byContradiction
  intro bad
  have root (z : Fin h) : ∃ x, x*x = z :=
    Classical.byContradiction (fun no => bad ⟨z,fun x eq => no ⟨x,eq⟩⟩)
  let f z := Classical.choose (root z)
  have spec (z) : f z * f z = z := Classical.choose_spec (root z)
  have inj : Function.Injective f := by
    intro i j eq
    exact (spec i).symm.trans (by rw [eq,spec])
  let u : Fin h := ⟨1,by omega⟩
  let v : Fin h := ⟨h-1,by omega⟩
  have sum : u+v = 0 := by
    apply Fin.ext
    change (1+(h-1))%h = 0
    rw [show 1+(h-1) = h by omega,Nat.mod_self]
  have squares : u*u = v*v := by grind
  obtain ⟨i,hi⟩ := onto_self inj u
  obtain ⟨j,hj⟩ := onto_self inj v
  have ij : i = j := by rw [← spec i, ← spec j,hi,hj,squares]
  have eq : (1 : Nat) = h-1 := congrArg Fin.val (hi.symm.trans ((congrArg f ij).trans hj))
  omega

private theorem nonzero {κ : Fin h} (ns : Nonsquare κ) : κ ≠ 0 := by
  intro eq
  exact ns 0 (by rw [Fin.zero_mul,eq])

private theorem cancel (pr : PrimeModulus h) {a : Fin h} (nz : a ≠ 0) :
    Function.Injective (fun x : Fin h => a*x) := by
  intro b c eq
  have zero : a*(b-c) = 0 := by grind
  have unit := primeUnits pr a.isLt a.val (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr nz))
    (Nat.le_refl _)
  have div : h ∣ a.val * (b-c).val := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Fin.val_mul,zero,Fin.val_zero]
  have rem := Nat.mod_eq_zero_of_dvd (unit.dvd_of_dvd_mul_left div)
  rw [Nat.mod_eq_of_lt (b-c).isLt] at rem
  have hx : b-c = 0 := Fin.ext rem
  grind

private theorem mul_ne (pr : PrimeModulus h) {a b : Fin h} (na : a ≠ 0) (nb : b ≠ 0) :
    a*b ≠ 0 := fun hz => nb (cancel pr na (show a*b = a*0 by rw [hz,Fin.mul_zero]))

/-- The two cross-layer equations have trivial kernel, including when
the difference of toggle values is zero. -/
theorem matrix (pr : PrimeModulus h) {κ : Fin h} (ns : Nonsquare κ)
    {t e x y : Fin h} (dt : t ≠ 0) (first : t*x + e*y = 0)
    (second : t*y + κ*e*x = 0) : x = 0 ∧ y = 0 := by
  have det : t*t ≠ κ*e*e := by
    intro collapse
    by_cases z : e = 0
    · exact mul_ne pr dt dt (by simpa [z] using collapse)
    · obtain ⟨a,ha⟩ := onto_self (cancel pr z) t
      change e*a = t at ha
      have eq : (e*e)*(a*a) = (e*e)*κ := by grind
      exact ns a (cancel pr (mul_ne pr z z) eq)
  have dn : t*t-κ*e*e ≠ 0 := fun eq => det (by grind)
  have dx : (t*t - κ*e*e)*x = 0 := by grind
  have dy : (t*t - κ*e*e)*y = 0 := by grind
  exact ⟨cancel pr dn (dx.trans (Fin.mul_zero _).symm),
    cancel pr dn (dy.trans (Fin.mul_zero _).symm)⟩

variable {c : Nat}

def tag (hp : 4 ≤ p) (z : Vertex m n c) : Fin p :=
  ⟨2*((z.i+z.j)%4/2) + z.j%2,by omega⟩

def coordI (h : Nat) [NeZero h] (z : Vertex m n c) : Fin h := Fin.ofNat h ((z.i+z.j)/4)
def coordJ (h : Nat) [NeZero h] (z : Vertex m n c) : Fin h := Fin.ofNat h (z.j/2)

private theorem residues {hp : 4 ≤ p} {x y : Vertex m n c} (eq : tag hp x = tag hp y) :
    (x.i+x.j)%4 = (y.i+y.j)%4 ∧ x.j%2 = y.j%2 := by
  have hx := x.color
  have hy := y.color
  have h := congrArg Fin.val eq
  simp only [tag] at h
  omega

/-- The row bound 4h and column bound 2h remove all wrap ambiguity. -/
theorem restore (hm : m ≤ 4*h) (hn : n ≤ 2*h) {hp : 4 ≤ p} {a b : Vertex m n c}
    (ht : tag hp a = tag hp b)
    (hi : coordI h a = coordI h b) (hj : coordJ h a = coordJ h b) : a = b := by
  obtain ⟨r,s⟩ := residues ht
  have i1 := a.hi
  have i2 := b.hi
  have j1 := a.hj
  have j2 := b.hj
  have ii := congrArg Fin.val hi
  have jj := congrArg Fin.val hj
  simp only [coordI,coordJ,Fin.val_ofNat] at ii jj
  rw [Nat.mod_eq_of_lt (show a.j/2 < h by omega),
    Nat.mod_eq_of_lt (show b.j/2 < h by omega)] at jj
  have je : a.j = b.j := by omega
  obtain ⟨k,l,eq⟩ := Nat.mod_eq_mod_iff.mp ii
  have em : a.i % (4*h) = b.i % (4*h) := by
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨k,l,?_⟩
    rw [Nat.mul_left_comm k 4, Nat.mul_left_comm l 4]
    omega
  rw [Nat.mod_eq_of_lt (show a.i < 4*h by omega),
    Nat.mod_eq_of_lt (show b.i < 4*h by omega)] at em
  cases a
  cases b
  simp only at em je
  subst_vars
  rfl

private theorem add_residue {a b x y : Nat} (eq : a+y = x+b) :
    Fin.ofNat h a - Fin.ofNat h b = Fin.ofNat h x - Fin.ofNat h y := by
  have he : Fin.ofNat h a + Fin.ofNat h y = Fin.ofNat h x + Fin.ofNat h b := by
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_ofNat,Nat.mod_add_mod,Nat.add_mod_mod,eq]
  grind

private theorem step_sum {a b x y : Nat} (adj : Adj a b x y) :
    a+b+1 = x+y ∨ x+y+1 = a+b := by unfold Adj at adj; omega

private theorem carry {a b x y : Nat} (e : a+1 = x ∨ x+1 = a)
    (f : b+1 = y ∨ y+1 = b) (r : a%4 = b%4) (s : x%4 = y%4) :
    a+y = b+x ∧ x/4+b/4 = a/4+y/4 := by omega

private theorem axis {i j k l : Nat} (e : Adj i j k l) :
    (j%2 = l%2 → j = l) ∧ (j%2 ≠ l%2 → i = k) := by unfold Adj at e; omega

/-- Equal tags on two edges imply identical changes in the two quotient
coordinates, including borrows in the negative directions. -/
theorem transport {hp : 4 ≤ p} {hq : 4 ≤ q} {e f : Edge m n}
    (hb : tag hp e.b = tag hp f.b) (hw : tag hq e.w = tag hq f.w) :
    coordI h e.w - coordI h f.w = coordI h e.b - coordI h f.b ∧
    coordJ h e.w - coordJ h f.w = coordJ h e.b - coordJ h f.b := by
  obtain ⟨r,s⟩ := residues hb
  obtain ⟨t,w⟩ := residues hw
  obtain ⟨delta,diff⟩ := carry (step_sum e.step) (step_sum f.step) r t
  refine ⟨add_residue diff, add_residue ?_⟩
  by_cases same : e.b.j%2 = e.w.j%2
  · have a := (axis e.step).1 same
    have b := (axis f.step).1 (s.symm.trans (same.trans w))
    omega
  · have a := (axis e.step).2 same
    have b := (axis f.step).2 (by rw [← s, ← w]; exact same)
    omega

private theorem positive (h : Nat) [NeZero h] : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)

/-- The four independent choices in a layer, with the layer number. -/
structure Row (p q h d : Nat) where
  t : Fin (d+1)
  x : Fin p
  y : Fin q
  u : Fin h
  w : Fin h

abbrev Rows (p q h d : Nat) := Fin (d+1) × (Fin (p*h) × Fin (q*h))

def encode (r : Row p q h d) : Rows p q h d :=
  (r.t,pack (r.x,r.u),pack (r.y,r.w))

def decode (z : Rows p q h d) : Row p q h d :=
  let a := unpair (positive h) z.2.1
  let b := unpair (positive h) z.2.2
  ⟨z.1,a.1,b.1,a.2,b.2⟩

@[simp] theorem unpack (r : Row p q h d) : decode (encode r) = r := by
  simp [encode,decode]

@[simp] theorem repack (z : Rows p q h d) : encode (decode z) = z := by
  exact Prod.ext rfl (Prod.ext (pack_unpair (positive h) z.2.1)
    (pack_unpair (positive h) z.2.2))

def time (h : Nat) [NeZero h] (t : Fin (d+1)) : Fin h := Fin.ofNat h t.val

def toggle (h : Nat) [NeZero h] (t : Fin (d+1)) (x : Fin p) : Fin h :=
  if t.val = 1 ∧ x.val = 0 then 1 else 0

def black (hp : 4 ≤ p) (P : Shifts p d) (r : Row p q h d) (b : Vertex m n 0) :
    Fin p × Fin h :=
  (P.put r.t r.x (tag hp b),
   r.u + time h r.t * coordI h b + toggle h r.t r.x * coordJ h b)

def white (hq : 4 ≤ q) (Q : Shifts q d) (κ : Fin h)
    (r : Row p q h d) (w : Vertex m n 1) : Fin q × Fin h :=
  (Q.put r.t r.y (tag hq w),
   r.w + time h r.t * coordJ h w + κ * toggle h r.t r.x * coordI h w)

/-- Every symbol is packed as coarse*h + fine. -/
def table (m n : Nat) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (P : Shifts p d) (Q : Shifts q d) (κ : Fin h) :
    Base (graph m n) (p*h) (q*h) d (Fin (p*h) × Fin (q*h)) where
  black z b := pack (black hp P (decode z) b)
  white z w := pack (white hq Q κ (decode z) w)

variable {hp : 4 ≤ p} {hq : 4 ≤ q} {P : Shifts p d} {Q : Shifts q d} {κ : Fin h}

private theorem split_hit {r s : Rows p q h d} {e : Edge m n}
    (hit : (table m n hp hq P Q κ).atEdge r e = (table m n hp hq P Q κ).atEdge s e) :
    black hp P (decode r) e.b = black hp P (decode s) e.b ∧
    white hq Q κ (decode r) e.w = white hq Q κ (decode s) e.w :=
  ⟨pack_inj (positive h) (congrArg Prod.fst hit),
   pack_inj (positive h) (congrArg Prod.snd hit)⟩

private theorem offset (x a b : Fin h) : x - b - a + a + b = x := by grind

theorem cover (m n : Nat) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (P : Shifts p d) (Q : Shifts q d) (κ : Fin h) :
    Covers (table m n hp hq P Q κ) := by
  intro t e z
  let E : Edge m n := e
  let a := unpair (a:=p) (positive h) z.1
  let b := unpair (a:=q) (positive h) z.2
  obtain ⟨x,hx⟩ := P.onto t (tag hp E.b) a.1
  obtain ⟨y,hy⟩ := Q.onto t (tag hq E.w) b.1
  let u := a.2 - toggle h t x * coordJ h E.b - time h t * coordI h E.b
  let w := b.2 - κ * toggle h t x * coordI h E.w - time h t * coordJ h E.w
  let r : Row p q h d := ⟨t,x,y,u,w⟩
  have ha : black hp P r E.b = a := Prod.ext hx (offset _ _ _)
  have hb : white hq Q κ r E.w = b := Prod.ext hy (offset _ _ _)
  refine ⟨(encode r).2,?_⟩
  change (pack (black hp P (decode (encode r)) E.b),
    pack (white hq Q κ (decode (encode r)) E.w)) = z
  rw [unpack,ha,hb]
  exact Prod.ext (pack_unpair _ _) (pack_unpair _ _)

private theorem offset_inj {x y a b : Fin h} (eq : x+a+b = y+a+b) : x = y := by grind

private theorem recover_row {r s : Row p q h d} (ht : r.t = s.t) (e : Edge m n)
    (be : black hp P r e.b = black hp P s e.b)
    (we : white hq Q κ r e.w = white hq Q κ s e.w) : r = s := by
  rcases r with ⟨t,x,y,u,w⟩
  rcases s with ⟨t',x',y',u',w'⟩
  change t = t' at ht
  subst t'
  have hx : x = x' := P.inj t (tag hp e.b) (congrArg Prod.fst be)
  have hy : y = y' := Q.inj t (tag hq e.w) (congrArg Prod.fst we)
  subst x'
  subst y'
  have he := congrArg Prod.snd be
  have hf := congrArg Prod.snd we
  simp only [black] at he
  simp only [white] at hf
  have hu := offset_inj he
  have hw := offset_inj hf
  subst u'
  subst w'
  rfl

theorem exact_layer (m n : Nat) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (P : Shifts p d) (Q : Shifts q d) (κ : Fin h) :
    Exact (table m n hp hq P Q κ) := by
  intro t e a b eq
  obtain ⟨he,hf⟩ := split_hit (e:=e) eq
  have r := recover_row (hp:=hp) (hq:=hq) (P:=P) (Q:=Q) (κ:=κ)
    (r:=decode (p:=p) (q:=q) (h:=h) (t,a)) (s:=decode (t,b)) rfl e he hf
  have hrow := congrArg encode r
  rw [repack,repack] at hrow
  exact congrArg Prod.snd hrow

private theorem time_ne (dh : d < h) {t s : Fin (d+1)} (ne : t ≠ s) :
    time h t - time h s ≠ 0 := by
  intro eq
  have he : time h t = time h s := by grind
  have v := congrArg Fin.val he
  simp only [time,Fin.val_ofNat] at v
  rw [Nat.mod_eq_of_lt (show t.val < h by omega),
    Nat.mod_eq_of_lt (show s.val < h by omega)] at v
  exact ne (Fin.ext v)

private theorem subtract {x y t s a b i j k l : Fin h}
    (first : x+t*i+a*j = y+s*i+b*j)
    (second : x+t*k+a*l = y+s*k+b*l) :
    (t-s)*(i-k)+(a-b)*(j-l) = 0 := by grind

private theorem common_edge (pr : PrimeModulus h) (ns : Nonsquare κ)
    (hm : m ≤ 4*h) (hn : n ≤ 2*h) (dh : d < h)
    (r s : Row p q h d) (ne : r.t ≠ s.t) (e f : Edge m n)
    (be : black hp P r e.b = black hp P s e.b)
    (we : white hq Q κ r e.w = white hq Q κ s e.w)
    (bf : black hp P r f.b = black hp P s f.b)
    (wf : white hq Q κ r f.w = white hq Q κ s f.w) : e = f := by
  have hb : tag hp e.b = tag hp f.b := P.recover _ _ ne r.x s.x _ _
    (congrArg Prod.fst be) (congrArg Prod.fst bf)
  have hw : tag hq e.w = tag hq f.w := Q.recover _ _ ne r.y s.y _ _
    (congrArg Prod.fst we) (congrArg Prod.fst wf)
  obtain ⟨di,dj⟩ := transport (h:=h) hb hw
  have b1 := congrArg Prod.snd be
  have b2 := congrArg Prod.snd bf
  have w1 := congrArg Prod.snd we
  have w2 := congrArg Prod.snd wf
  simp only [black] at b1 b2
  simp only [white] at w1 w2
  have bx := subtract b1 b2
  have wy := subtract w1 w2
  have dist (x y : Fin h) : κ*x - κ*y = κ*(x-y) := by grind
  rw [di,dj,dist] at wy
  obtain ⟨ci,cj⟩ := matrix pr ns (time_ne dh ne) bx wy
  have ib : coordI h e.b = coordI h f.b := by grind
  have jb : coordJ h e.b = coordJ h f.b := by grind
  have iw : coordI h e.w = coordI h f.w := by grind
  have jw : coordJ h e.w = coordJ h f.w := by grind
  have eb := restore hm hn hb ib jb
  have ew := restore hm hn hw iw jw
  cases e
  cases f
  simp only at eb ew
  subst_vars
  rfl

theorem separated (hp : 4 ≤ p) (hq : 4 ≤ q) (P : Shifts p d) (Q : Shifts q d)
    (pr : PrimeModulus h) (ns : Nonsquare κ)
    (hm : m ≤ 4*h) (hn : n ≤ 2*h) (dh : d < h) :
    Separates (table m n hp hq P Q κ) := by
  intro t s ne a b e f he hf
  obtain ⟨be,we⟩ := split_hit (e:=e) he
  obtain ⟨bf,wf⟩ := split_hit (e:=f) hf
  exact common_edge pr ns hm hn dh (decode (t,a)) (decode (s,b)) ne e f be we bf wf

end Twin

/-! ### Distinguishing columns without choosing symbol names -/

def SamePartition {A B : Type} (f : R → A) (g : R → B) :=
  ∀ r s, f r = f s ↔ g r = g s

def Distinct (M : Table G v u R) :=
  (∀ b c, SamePartition (fun r => M.black r b) (fun r => M.black r c) → b = c) ∧
  (∀ w z, SamePartition (fun r => M.white r w) (fun r => M.white r z) → w = z) ∧
  ∀ b w, ¬ SamePartition (fun r => M.black r b) (fun r => M.white r w)

/-- Independent names for every symbol in every column. -/
def named {Z : Type} (M : Table G v u R)
    (L : ∀ b, Fin (v b) → Z) (H : ∀ w, Fin (u w) → Z) :
    G.B ⊕ G.W → (R → Z)
  | .inl b => fun r => L b (M.black r b)
  | .inr w => fun r => H w (M.white r w)

private theorem same_of_equal {A B Z : Type} {f : R → A} {g : R → B}
    {l : A → Z} {r : B → Z} (il : Function.Injective l) (ir : Function.Injective r)
    (eq : (fun i => l (f i)) = (fun i => r (g i))) : SamePartition f g := by
  intro i j
  have a : l (f i) = r (g i) := congrFun eq i
  have b : l (f j) = r (g j) := congrFun eq j
  exact ⟨fun e => ir (a.symm.trans ((congrArg l e).trans b)),
    fun e => il (a.trans ((congrArg r e).trans b.symm))⟩

/-- This includes permutations and even arbitrary independent injections
into a common alphabet. -/
theorem rename_injective {M : Table G v u R} (diff : Distinct M) {Z : Type}
    (L : ∀ b, Fin (v b) → Z) (H : ∀ w, Fin (u w) → Z)
    (il : ∀ b, Function.Injective (L b)) (ih : ∀ w, Function.Injective (H w)) :
    Function.Injective (named M L H) := by
  rintro (b|w) (c|z) eq
  · exact congrArg Sum.inl (diff.1 b c (same_of_equal (il b) (il c) eq))
  · exact False.elim (diff.2.2 b z (same_of_equal (il b) (ih z) eq))
  · exact False.elim (diff.2.2 c w (same_of_equal (il c) (ih w) eq.symm))
  · exact congrArg Sum.inr (diff.2.1 w z (same_of_equal (ih w) (ih z) eq))

namespace Twin
open Grid
variable [NeZero h] {hp : 4 ≤ p} {hq : 4 ≤ q}
  {P : Shifts p d} {Q : Shifts q d} {κ : Fin h}


private theorem first_black (b : Vertex m n 0) (x : Fin p) (y : Fin q) (u w : Fin h) :
    black hp P (⟨0,x,y,u,w⟩ : Row p q h d) b = (P.put 0 x (tag hp b),u) := by
  have tz : time h (0 : Fin (d+1)) = 0 := rfl
  simp [black,tz,toggle,Fin.zero_mul]

private theorem first_white (b : Vertex m n 1) (x : Fin p) (y : Fin q) (u w : Fin h) :
    white hq Q κ (⟨0,x,y,u,w⟩ : Row p q h d) b = (Q.put 0 y (tag hq b),w) := by
  have tz : time h (0 : Fin (d+1)) = 0 := rfl
  simp [white,tz,toggle,Fin.zero_mul,Fin.mul_zero]

/-- Match the symbol of the first column on layer zero. Equality of
partitions gives a second match, forcing equal tags by shift recovery.
No normalization of the coarse shifts at zero is needed. -/
private theorem compare_black (P : Shifts p d) (hp : 4 ≤ p) {a b : Vertex m n 0}
    (same : SamePartition (fun r : Row p q h d => black hp P r a)
      (fun r => black hp P r b)) (r : Row p q h d) (nt : r.t ≠ 0) :
    tag hp a = tag hp b ∧ black hp P r a = black hp P r b := by
  obtain ⟨x,hx⟩ := P.onto 0 (tag hp a) (black hp P r a).1
  let s : Row p q h d := ⟨0,x,r.y,(black hp P r a).2,0⟩
  have eq : black hp P r a = black hp P s a := by
    unfold s
    rw [first_black,hx]
  have eq' : black hp P r b = black hp P s b := (same r s).mp eq
  have tags : tag hp a = tag hp b := P.recover _ _ nt r.x x _ _
    (congrArg Prod.fst eq) (congrArg Prod.fst eq')
  refine ⟨tags,eq.trans (Eq.trans ?_ eq'.symm)⟩
  unfold s
  rw [first_black,first_black,tags]

private theorem compare_white (Q : Shifts q d) (hq : 4 ≤ q) {a b : Vertex m n 1}
    (same : SamePartition (fun r : Row p q h d => white hq Q κ r a)
      (fun r => white hq Q κ r b)) (r : Row p q h d) (nt : r.t ≠ 0) :
    tag hq a = tag hq b ∧ white hq Q κ r a = white hq Q κ r b := by
  obtain ⟨y,hy⟩ := Q.onto 0 (tag hq a) (white hq Q κ r a).1
  let s : Row p q h d := ⟨0,r.x,y,0,(white hq Q κ r a).2⟩
  have eq : white hq Q κ r a = white hq Q κ s a := by
    unfold s
    rw [first_white,hy]
  have eq' : white hq Q κ r b = white hq Q κ s b := (same r s).mp eq
  have tags : tag hq a = tag hq b := Q.recover _ _ nt r.y y _ _
    (congrArg Prod.fst eq) (congrArg Prod.fst eq')
  refine ⟨tags,eq.trans (Eq.trans ?_ eq'.symm)⟩
  unfold s
  rw [first_white,first_white,tags]

private def probe (h : Nat) [NeZero h] (hd : 1 ≤ d) (x : Fin p) (y : Fin q) :
    Row p q h d := ⟨⟨1,by omega⟩,x,y,0,0⟩

private theorem black_probe (hd : 1 ≤ d) (x : Fin p) (y : Fin q) (b : Vertex m n 0) :
    black hp P (probe h hd x y) b =
      (P.put ⟨1,by omega⟩ x (tag hp b),
       coordI h b + if x.val = 0 then coordJ h b else 0) := by
  have ht : time h (⟨1,by omega⟩ : Fin (d+1)) = 1 := rfl
  by_cases hx : x.val = 0 <;> simp [black,probe,ht,toggle,hx,Fin.one_mul,Fin.zero_mul]

private theorem white_probe (hd : 1 ≤ d) (x : Fin p) (y : Fin q) (w : Vertex m n 1) :
    white hq Q κ (probe h hd x y) w =
      (Q.put ⟨1,by omega⟩ y (tag hq w),
       coordJ h w + if x.val = 0 then κ*coordI h w else 0) := by
  have ht : time h (⟨1,by omega⟩ : Fin (d+1)) = 1 := rfl
  by_cases hx : x.val = 0 <;>
    simp [white,probe,ht,toggle,hx,Fin.one_mul,Fin.mul_one,Fin.mul_zero,Fin.zero_mul]

private theorem cancel_add {a b c : Fin h} (e : a+b = a+c) : b = c := by grind


private theorem probe_ne (hd : 1 ≤ d) (x : Fin p) (y : Fin q) :
    (probe h hd x y).t ≠ 0 := by
  intro eq
  have bad : (1 : Nat) = 0 := congrArg Fin.val eq
  omega

private theorem unique_black (hm : m ≤ 4*h) (hn : n ≤ 2*h) (hd : 1 ≤ d)
    (hq : 4 ≤ q) {a b : Vertex m n 0}
    (same : SamePartition (fun r : Row p q h d => black hp P r a)
      (fun r => black hp P r b)) : a = b := by
  let x0 : Fin p := ⟨0,by omega⟩
  let x1 : Fin p := ⟨1,by omega⟩
  let y : Fin q := ⟨0,by omega⟩
  obtain ⟨tagEq,on⟩ := compare_black P hp same _ (probe_ne hd x0 y)
  have off := (compare_black P hp same _ (probe_ne hd x1 y)).2
  rw [black_probe,black_probe,Prod.mk.injEq] at on off
  have ci : coordI h a = coordI h b := by simpa [x1] using off.2
  have mix : coordI h a + coordJ h a = coordI h b + coordJ h b := by
    simpa [x0] using on.2
  rw [ci] at mix
  exact restore hm hn tagEq ci (cancel_add mix)

private theorem unique_white (hm : m ≤ 4*h) (hn : n ≤ 2*h) (hd : 1 ≤ d)
    (hp : 4 ≤ p) (pr : PrimeModulus h) (ns : Nonsquare κ)
    {a b : Vertex m n 1}
    (same : SamePartition (fun r : Row p q h d => white hq Q κ r a)
      (fun r => white hq Q κ r b)) : a = b := by
  let x0 : Fin p := ⟨0,by omega⟩
  let x1 : Fin p := ⟨1,by omega⟩
  let y : Fin q := ⟨0,by omega⟩
  obtain ⟨tagEq,on⟩ := compare_white Q hq same _ (probe_ne hd x0 y)
  have off := (compare_white Q hq same _ (probe_ne hd x1 y)).2
  rw [white_probe,white_probe,Prod.mk.injEq] at on off
  have cj : coordJ h a = coordJ h b := by simpa [x1] using off.2
  have mix : coordJ h a + κ*coordI h a = coordJ h b + κ*coordI h b := by
    simpa [x0] using on.2
  rw [cj] at mix
  exact restore hm hn tagEq (cancel pr (nonzero ns) (cancel_add mix)) cj

private theorem encoded_black (r : Row p q h d) (b : Vertex m n 0) :
    (table m n hp hq P Q κ).black (encode r) b = pack (black hp P r b) := by
  simp only [table,unpack]

private theorem encoded_white (r : Row p q h d) (w : Vertex m n 1) :
    (table m n hp hq P Q κ).white (encode r) w = pack (white hq Q κ r w) := by
  simp only [table,unpack]

private theorem pack_eq {a b : Fin p × Fin h} : pack a = pack b ↔ a = b :=
  ⟨fun e => pack_inj (positive h) e,congrArg pack⟩

/-- Layer zero distinguishes opposite sides. The two settings on layer
one distinguish both quotient coordinates on each side. -/
theorem columns (hp : 4 ≤ p) (hq : 4 ≤ q) (P : Shifts p d) (Q : Shifts q d)
    (pr : PrimeModulus h) (ns : Nonsquare κ) (hm : m ≤ 4*h)
    (hn : n ≤ 2*h) (hd : 1 ≤ d) : Distinct (table m n hp hq P Q κ) := by
  refine ⟨?_,?_,?_⟩
  · intro a b same
    apply unique_black (hp:=hp) (P:=P) hm hn hd hq
    intro r s
    have eq := same (encode r) (encode s)
    simp only [encoded_black,pack_eq] at eq
    exact eq
  · intro a b same
    apply unique_white (hq:=hq) (Q:=Q) hm hn hd hp pr ns
    intro r s
    have eq := same (encode r) (encode s)
    simp only [encoded_white,pack_eq] at eq
    exact eq
  · intro b w same
    let x : Fin p := ⟨0,by omega⟩
    let y : Fin q := ⟨0,by omega⟩
    let z : Fin h := ⟨1,pr.1⟩
    let a : Row p q h d := ⟨0,x,y,0,0⟩
    let a' : Row p q h d := ⟨0,x,y,0,z⟩
    have eq := same (encode a) (encode a')
    simp only [encoded_black,encoded_white,pack_eq,a,a',first_black,first_white] at eq
    have bad : (0 : Nat) = 1 := congrArg Fin.val (congrArg Prod.snd (eq.mp True.intro))
    omega

/-- The actual table uses exactly (d+1)(ph)(qh) row indices. All the
properties here concern this one table. The final conjunct treats arbitrary
competitors under the exactly-d definition, with no layer requirement. -/
def Certified (m n a b d : Nat)
    (M : Base (graph m n) a b d (Fin a × Fin b)) :=
  Covers M ∧ Exact M ∧ Separates M ∧ Detects M d ∧ Distinct M ∧
    ∀ N (T : Table (graph m n) (fun _ => a) (fun _ => b) (Fin N)),
      DetectsExactly T d → (d+1)*(a*b) ≤ N

theorem certify (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (P : Shifts p d) (Q : Shifts q d) (pr : PrimeModulus h) (ns : Nonsquare κ)
    (rows : m ≤ 4*h) (cols : n ≤ 2*h) (hd : 1 ≤ d) (dh : d < h) :
    Certified m n (p*h) (q*h) d (table m n hp hq P Q κ) := by
  have cov := cover m n hp hq P Q κ
  have sep := separated hp hq P Q pr ns rows cols dh
  refine ⟨cov,exact_layer _ _ _ _ _ _ _,sep,layerCriterion cov sep,
    columns hp hq P Q pr ns rows cols hd,?_⟩
  intro N T det
  have ph : h ≤ p*h := by simpa using Nat.mul_le_mul_right h (show 1 ≤ p by omega)
  have qh := Nat.mul_pos (show 0 < q by omega) (positive h)
  have prod : d < p*h*(q*h) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le dh ph)
      (by simpa using Nat.mul_le_mul_left (p*h) qh)
  exact lower (other hm hn) ((exact_iff_edge (M:=T) (origin hm hn) prod).mp det)
    (origin hm hn)

omit [NeZero h]

/-- Theorem B with any two coarse shift families. The odd prime and a
suitable nonsquare are fully accounted for on the fine side. -/
theorem theoremB (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (P : Shifts p d) (Q : Shifts q d) (pr : PrimeModulus h) (big : 2 < h)
    (rows : m ≤ 4*h) (cols : n ≤ 2*h) (hd : 1 ≤ d) (dh : d < h) :
    ∃ M : Base (graph m n) (p*h) (q*h) d (Fin (p*h) × Fin (q*h)),
      Certified m n (p*h) (q*h) d M := by
  letI : NeZero h := ⟨by omega⟩
  obtain ⟨k,ns⟩ := nonsquare_exists big
  exact ⟨_,certify hm hn hp hq P Q pr ns rows cols hd dh⟩

/-- Specialization to the field-operation interface of Theorem A. -/
theorem field_case (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (A : Arithmetic p) (B : Arithmetic q) (pr : PrimeModulus h) (big : 2 < h)
    (rows : m ≤ 4*h) (cols : n ≤ 2*h) (hd : 1 ≤ d)
    (dp : d < p) (dq : d < q) (dh : d < h) :
    ∃ M : Base (graph m n) (p*h) (q*h) d (Fin (p*h) × Fin (q*h)),
      Certified m n (p*h) (q*h) d M :=
  theoremB hm hn hp hq (affine A dp) (affine B dq) pr big rows cols hd dh

/-- A completely concrete family with the coarse shifts also modular. -/
theorem prime_case (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (pp : PrimeModulus p) (pq : PrimeModulus q) (pr : PrimeModulus h) (big : 2 < h)
    (rows : m ≤ 4*h) (cols : n ≤ 2*h) (hd : 1 ≤ d)
    (dp : d < p) (dq : d < q) (dh : d < h) :
    ∃ M : Base (graph m n) (p*h) (q*h) d (Fin (p*h) × Fin (q*h)),
      Certified m n (p*h) (q*h) d M :=
  theoremB hm hn hp hq (cyclic (by omega) (primeUnits pp dp))
    (cyclic (by omega) (primeUnits pq dq)) pr big rows cols hd dh

end Twin

namespace Twin
open Grid

private theorem prime_three : PrimeModulus 3 := by
  refine ⟨by decide,?_⟩
  intro i div
  have hi := Nat.le_of_dvd (by decide : 0 < 3) div
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 3) div)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 3) div)
  · exact Or.inr rfl

def modFive : Shifts 5 2 := cyclic (by decide) (by
  intro i hi le
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide)

/-- The parameters and operations of examples/distinct.json. -/
def exampleTable := table 12 6 (by decide : 4 ≤ 4) (by decide : 4 ≤ 5)
  (affine Examples.field4 (by decide : 2 < 4)) modFive (2 : Fin 3)

theorem distinct540 : Certified 12 6 12 15 2 exampleTable :=
  certify (m:=12) (n:=6) (p:=4) (q:=5) (h:=3) (d:=2)
    (by decide) (by decide) (by decide) (by decide)
    (affine Examples.field4 (by decide : 2 < 4)) modFive prime_three
    (κ:=(2 : Fin 3)) (by unfold Nonsquare; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

end Twin

/-! ### Theorem C: distinguishing columns after splitting symbols -/

private theorem first_inj (A : Groups p n) : Function.Injective (fun x => A.sym x 0) := by
  intro x y eq
  exact (A.project x 0 (A.pos x)).symm.trans
    ((congrArg A.key eq).trans (A.project y 0 (A.pos y)))

private theorem restrict_partition {S A B X Y : Type} {f : R → A} {g : R → B}
    {F : S → X} {H : S → Y} {a : A → X} {b : B → Y}
    (ia : Function.Injective a) (ib : Function.Injective b)
    (keep : ∀ r, ∃ s, F s = a (f r) ∧ H s = b (g r))
    (rel : SamePartition F H) : SamePartition f g := by
  intro i j
  obtain ⟨s,fs,hs⟩ := keep i
  obtain ⟨t,ft,ht⟩ := keep j
  have eq := rel s t
  rw [fs,ft,hs,ht] at eq
  exact ⟨fun e => ib (eq.mp (congrArg a e)),fun e => ia (eq.mpr (congrArg b e))⟩

/-- Preservation uses only the k = 0 rows in (6). Any expanded table
containing this slice inherits column distinction, even with unequal groups. -/
theorem split_columns {S : Type} {M : Base G p q d R} (diff : Distinct M)
    (A : ∀ b, Groups p (v b)) (D : ∀ w, Groups q (u w)) (T : Table G v u S)
    (keep : ∀ r, ∃ s, (∀ b, T.black s b = (A b).sym (M.black r b) 0) ∧
      (∀ w, T.white s w = (D w).sym (M.white r w) 0)) :
    Distinct T := by
  refine ⟨?_,?_,?_⟩
  · intro a b rel
    apply diff.1 a b
    apply restrict_partition (first_inj (A a)) (first_inj (A b)) _ rel
    intro r
    obtain ⟨s,hs,_⟩ := keep r
    exact ⟨s,hs a,hs b⟩
  · intro a b rel
    apply diff.2.1 a b
    apply restrict_partition (first_inj (D a)) (first_inj (D b)) _ rel
    intro r
    obtain ⟨s,_,hs⟩ := keep r
    exact ⟨s,hs a,hs b⟩
  · intro a b rel
    apply diff.2.2 a b
    apply restrict_partition (first_inj (A a)) (first_inj (D b)) _ rel
    intro r
    obtain ⟨s,ha,hb⟩ := keep r
    exact ⟨s,ha a,hb b⟩

#print axioms exact_iff
#print axioms exact_iff_edge
#print axioms support_bound
#print axioms unique_agreement
#print axioms edge_bound
#print axioms Twin.nonsquare_exists
#print axioms Twin.matrix
#print axioms Twin.transport
#print axioms Twin.columns
#print axioms rename_injective
#print axioms Twin.certify
#print axioms Twin.theoremB
#print axioms Twin.field_case
#print axioms Twin.prime_case
#print axioms Twin.distinct540
#print axioms split_columns

end GridMDA.Extension
