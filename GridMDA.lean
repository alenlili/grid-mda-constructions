import Init

/-!
Mixed-level detection on bipartite graphs and grids. All row counts are
realized by finite index types. The fault list may be empty or repeat entries.
-/
namespace GridMDA

/-- Black and white vertices, with an arbitrary set of allowed edges. -/
structure Graph where
  B : Type
  W : Type
  E : Type
  b : E → B
  w : E → W

variable {G : Graph} {v : G.B → Nat} {u : G.W → Nat} {R : Type} {d n : Nat}

abbrev Pair (G : Graph) (v : G.B → Nat) (u : G.W → Nat) (e : G.E) :=
  Fin (v (G.b e)) × Fin (u (G.w e))

structure Table (G : Graph) (v : G.B → Nat) (u : G.W → Nat) (R : Type) where
  black : R → (b : G.B) → Fin (v b)
  white : R → (w : G.W) → Fin (u w)

def Table.atEdge (M : Table G v u R) (r : R) (e : G.E) : Pair G v u e :=
  (M.black r (G.b e), M.white r (G.w e))

abbrev Interaction (G : Graph) (v : G.B → Nat) (u : G.W → Nat) :=
  (e : G.E) × Pair G v u e

def Hit (M : Table G v u R) (r : R) (T : Interaction G v u) : Prop :=
  M.atEdge r T.1 = T.2

/-- Equation (1). The left side is containment in the union of failure supports. -/
def Detects (M : Table G v u R) (d : Nat) : Prop :=
  ∀ k ≤ d, ∀ (F : Fin k → Interaction G v u) (T : Interaction G v u),
    (∀ r, Hit M r T → ∃ i, Hit M r (F i)) ↔ ∃ i, F i = T

private theorem fit {α : Type} {k : Nat} (f : Fin k → α) (hf : Function.Injective f)
    (l : List α) (hl : ∀ i, f i ∈ l) : k ≤ l.length := by
  classical
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have h := ih (fun i => f i.succ)
      (fun _ _ h => Fin.succ_inj.mp (hf h)) (l.erase (f 0))
      (fun i => (List.mem_erase_of_ne (fun h => Fin.succ_ne_zero i (hf h))).mpr (hl _))
    rw [List.length_erase_of_mem (hl 0)] at h
    have : 0 < l.length := List.length_pos_of_mem (hl 0)
    omega

private theorem countFin {k : Nat} (f : Fin k → Fin n) (hf : Function.Injective f) :
    k ≤ n := by
  have h := fit (fun i => (f i).val) (fun _ _ he => hf (Fin.ext he)) (List.range n)
    (fun i => List.mem_range.mpr (f i).isLt)
  simpa using h

/-- Decode a rectangular row index. -/
def unpair {a c : Nat} (hc : 0 < c) (k : Fin (a * c)) : Fin a × Fin c :=
  (⟨k.val / c, (Nat.div_lt_iff_lt_mul hc).mpr k.isLt⟩,
   ⟨k.val % c, Nat.mod_lt _ hc⟩)

def pack {a c : Nat} (z : Fin a × Fin c) : Fin (a * c) :=
  ⟨z.1.val * c + z.2.val, by
    have h := Nat.mul_le_mul_right c z.1.isLt
    rw [Nat.succ_mul] at h
    omega⟩

@[simp] theorem pack_unpair {a c : Nat} (hc : 0 < c) (k : Fin (a*c)) :
    pack (unpair hc k) = k := by
  apply Fin.ext
  change k.val / c * c + k.val % c = _
  rw [Nat.mul_comm, Nat.div_add_mod]

@[simp] theorem unpair_pack {a c : Nat} (hc : 0 < c) (z : Fin a × Fin c) :
    unpair hc (pack z) = z := by
  apply Prod.ext <;> apply Fin.ext
  · change (z.1.val*c + z.2.val) / c = _
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hc,
        Nat.div_eq_of_lt z.2.isLt, Nat.zero_add]
  · change (z.1.val*c + z.2.val) % c = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2.isLt]

private theorem unpack_inj {a c : Nat} (hc : 0 < c) :
    Function.Injective (@unpair a c hc) := by
  intro i j h
  simpa using congrArg pack h

/-- Grow a set of witnesses. Each previous row is blocked on a different edge
from the target (the same alternative edge can be reused). -/
theorem manyRows {M : Table G v u R} (h : Detects M d) (T : Interaction G v u)
    (e : G.E) (he : e ≠ T.1) (k : Nat) (hk : k ≤ d+1) :
    ∃ f : Fin k → R, Function.Injective f ∧ ∀ i, Hit M (f i) T := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f, inj, hit⟩ := ih (by omega)
    let F : Fin k → Interaction G v u := fun i => ⟨e, M.atEdge (f i) e⟩
    have avoid : ∃ r, Hit M r T ∧ ∀ i, ¬ Hit M r (F i) := by
      apply Classical.byContradiction; intro bad
      have cover : ∀ r, Hit M r T → ∃ i, Hit M r (F i) := by
        intro r hr
        apply Classical.byContradiction; intro no
        exact bad ⟨r, hr, fun i hi => no ⟨i,hi⟩⟩
      obtain ⟨i, hi⟩ := (h k (by omega) F T).mp cover
      exact he (congrArg Sigma.fst hi)
    obtain ⟨r, hr, free⟩ := avoid
    have ne : ∀ i, r ≠ f i := fun i eq => free i (congrArg (fun z => M.atEdge z e) eq)
    let g : Fin (k+1) → R := Fin.cases r f
    refine ⟨g, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · exact fun _ => rfl
      · exact fun h => False.elim (ne b h)
      · exact fun h => False.elim (ne a h.symm)
      · exact fun h => congrArg Fin.succ (inj h)
    · exact Fin.cases hr hit

def OtherEdge (G : Graph) := ∀ e : G.E, ∃ f : G.E, f ≠ e

/-- Lower bound on every edge, for arbitrary arrays, with no layer hypothesis. -/
theorem lower (edges : OtherEdge G) {M : Table G v u (Fin n)} (h : Detects M d) (e : G.E) :
    (d+1) * (v (G.b e) * u (G.w e)) ≤ n := by
  classical
  let a := v (G.b e)
  let c := u (G.w e)
  change (d+1) * (a*c) ≤ n
  by_cases hp : 0 < a*c
  · have hc : 0 < c := Nat.pos_of_mul_pos_left hp
    obtain ⟨f, hf⟩ := edges e
    have many := fun z : Fin (a*c) =>
      manyRows h ⟨e,unpair hc z⟩ f hf (d+1) (Nat.le_refl _)
    let row (z : Fin (a*c)) := Classical.choose (many z)
    have spec (z : Fin (a*c)) : Function.Injective (row z) ∧
        ∀ i, M.atEdge (row z i) e = unpair hc z := Classical.choose_spec (many z)
    let read (s : Fin (d+1) × Fin (a*c)) := row s.2 s.1
    have hi : Function.Injective read := by
      rintro ⟨i,z⟩ ⟨j,w⟩ eq
      change row z i = row w j at eq
      have ez := (spec z).2 i
      rw [eq, (spec w).2] at ez
      have : w = z := unpack_inj hc ez
      subst w
      exact Prod.ext ((spec z).1 eq) rfl
    exact countFin (fun k => read (unpair hp k)) (fun _ _ eq => unpack_inj hp (hi eq))
  · rw [show a*c = 0 by omega, Nat.mul_zero]
    omega

def Covers (M : Table G v u (Fin (d+1) × R)) :=
  ∀ t e (z : Pair G v u e), ∃ r, M.atEdge (t,r) e = z

def Separates (M : Table G v u (Fin (d+1) × R)) :=
  ∀ t s, t ≠ s → ∀ r r' e f,
    M.atEdge (t,r) e = M.atEdge (s,r') e →
    M.atEdge (t,r) f = M.atEdge (s,r') f → e = f

/-- The layer criterion does not require simplicity within a layer. -/
theorem layerCriterion {M : Table G v u (Fin (d+1) × R)}
    (cov : Covers M) (sep : Separates M) : Detects M d := by
  classical
  intro k hk F T
  constructor
  · intro contained
    apply Classical.byContradiction; intro absent
    let r (t : Fin (d+1)) := Classical.choose (cov t T.1 T.2)
    have hits (t : Fin (d+1)) : Hit M (t, r t) T := Classical.choose_spec (cov t T.1 T.2)
    let i (t : Fin (d+1)) := Classical.choose (contained _ (hits t))
    have block (t : Fin (d+1)) : Hit M (t,r t) (F (i t)) :=
      Classical.choose_spec (contained _ (hits t))
    have inj : Function.Injective i := by
      intro t s eq
      apply Classical.byContradiction; intro diff
      have ht := block t
      rw [eq] at ht
      have same := sep t s diff (r t) (r s) T.1 (F (i s)).1
        ((hits t).trans (hits s).symm) (ht.trans (block s).symm)
      apply absent
      refine ⟨i s, ?_⟩
      have unique (A B : Interaction G v u) (ha : Hit M (s,r s) A)
          (hb : Hit M (s,r s) B) (h : A.1 = B.1) : A = B := by
        rcases A with ⟨e,z⟩
        rcases B with ⟨f,w⟩
        change e = f at h
        subst f
        exact congrArg (Sigma.mk e) (ha.symm.trans hb)
      exact unique _ _ (block s) (hits s) same.symm
    have := countFin i inj
    omega
  · rintro ⟨i,hi⟩ r hr
    exact ⟨i,hi.symm ▸ hr⟩

/-- A positive partition. Symbols have both a unique group and an offset.
Only in-range offsets are used by the construction. -/
structure Groups (p v : Nat) where
  size : Fin p → Nat
  pos : ∀ x, 0 < size x
  key : Fin v → Fin p
  off : Fin v → Nat
  sym : Fin p → Nat → Fin v
  bound : ∀ z, off z < size (key z)
  recover : ∀ z, sym (key z) (off z) = z
  project : ∀ x i, i < size x → key (sym x i) = x
  index : ∀ x i, i < size x → off (sym x i) = i

def equalGroups (p m : Nat) (hm : 0 < m) : Groups p (p*m) where
  size _ := m
  pos _ := hm
  key z := (unpair hm z).1
  off z := (unpair hm z).2.val
  sym x i := pack (x, ⟨i%m,Nat.mod_lt _ hm⟩)
  bound z := (unpair hm z).2.isLt
  recover z := by
    have h : (⟨(unpair hm z).2.val % m, Nat.mod_lt _ hm⟩ : Fin m) = (unpair hm z).2 :=
      Fin.ext (Nat.mod_eq_of_lt (unpair hm z).2.isLt)
    rw [h]
    exact pack_unpair hm z
  project x i _ := by simp
  index x i hi := by simpa using Nat.mod_eq_of_lt hi

/-- Equation (6). A complete interval of c residues lies in every black fibre. -/
theorem block {a c C i j : Nat} (hi : i < a) (hj : j < c) (h : a*c ≤ C) :
    ∃ k < C, k*a / C = i ∧ k%c = j := by
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  let l := (i*C+a-1)/a
  have lo : i*C ≤ l*a := by
    have ha' := Nat.mod_lt (i*C+a-1) ha
    have de := Nat.div_add_mod (i*C+a-1) a
    rw [Nat.mul_comm l a]
    unfold l
    omega
  have up : l*a < i*C+a := by
    have := Nat.div_mul_le_self (i*C+a-1) a
    unfold l
    omega
  have interval : ∃ k, l ≤ k ∧ k < l+c ∧ k%c = j := by
    have div := Nat.div_add_mod l c
    have rem := Nat.mod_lt l hc
    by_cases ht : l%c ≤ j
    · refine ⟨j + c*(l/c), by omega, by omega, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    · refine ⟨j + c*(l/c+1), by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  obtain ⟨k, lk, ku, hj'⟩ := interval
  have kLo := Nat.le_trans lo (Nat.mul_le_mul_right a lk)
  have kUp : k*a < (i+1)*C := by
    have bb := Nat.mul_le_mul_right a ku
    rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm c a] at bb
    rw [Nat.succ_mul]
    omega
  have hh := Nat.lt_of_lt_of_le kUp (Nat.mul_le_mul_right C hi)
  rw [Nat.mul_comm a C] at hh
  exact ⟨k, Nat.lt_of_mul_lt_mul_right hh, Nat.div_eq_of_lt_le kLo kUp, hj'⟩

/-- Exact optimality at an indicated edge. The second conjunct also certifies
that no other edge has a larger product. -/
def Optimal (G : Graph) (v : G.B → Nat) (u : G.W → Nat) (d : Nat) (e : G.E) :=
  let N := (d+1) * (v (G.b e) * u (G.w e))
  (∃ M : Table G v u (Fin N), Detects M d) ∧
  (∀ f, v (G.b f) * u (G.w f) ≤ v (G.b e) * u (G.w e)) ∧
  ∀ n, ∀ M : Table G v u (Fin n), Detects M d → N ≤ n

theorem attain (edges : OtherEdge G) (e : G.E)
    (hb : 0 < v (G.b e)) (hw : 0 < u (G.w e))
    (M : Table G v u (Fin (d+1) × Pair G v u e)) (cov : Covers M) (sep : Separates M) :
    Optimal G v u d e := by
  let N := (d+1) * (v (G.b e) * u (G.w e))
  let decode (i : Fin N) :=
    let z := unpair (Nat.mul_pos hb hw) i
    (z.1, unpair hw z.2)
  let A : Table G v u (Fin N) := ⟨fun i => M.black (decode i), fun i => M.white (decode i)⟩
  have ha : Detects A d := by
    intro k hk F T
    refine ⟨fun sub => (layerCriterion cov sep k hk F T).mp ?_, ?_⟩
    · rintro ⟨t,z⟩ ht
      have hdec : decode (pack (t, pack z)) = (t,z) := by simp [decode]
      rw [← hdec] at ht ⊢
      exact sub _ ht
    · rintro ⟨i,hi⟩ r hr
      exact ⟨i, hi.symm ▸ hr⟩
  exact ⟨⟨A, ha⟩, fun f => Nat.le_of_mul_le_mul_left (lower edges ha f) (by omega),
    fun _ _ h => lower edges h e⟩

variable {p q : Nat}

abbrev Base (G : Graph) (p q d : Nat) (R : Type) :=
  Table G (fun _ => p) (fun _ => q) (Fin (d+1) × R)

def Exact (M : Base G p q d R) :=
  ∀ t e, Function.Injective (fun r => M.atEdge (t,r) e)

/-- The sizes are evaluated on the actual base row, not just by vertex. -/
def cost (M : Base G p q d R)
    (A : ∀ b, Groups p (v b)) (D : ∀ w, Groups q (u w))
    (e : G.E) (r : Fin (d+1) × R) :=
  (A (G.b e)).size (M.black r (G.b e)) * (D (G.w e)).size (M.white r (G.w e))

def Dominates (M : Base G p q d R)
    (A : ∀ b, Groups p (v b)) (D : ∀ w, Groups q (u w)) (star : G.E) :=
  ∀ r e, cost M A D e r ≤ cost M A D star r

/-- Theorem C. Indexing each expanded layer by the star edge gives its exact
size without needing a separate summation over variable block lengths. -/
theorem theoremC (edges : OtherEdge G) (M : Base G p q d R)
    (cov : Covers M) (exactly : Exact M) (sep : Separates M)
    (A : ∀ b, Groups p (v b)) (D : ∀ w, Groups q (u w))
    (star : G.E) (dom : Dominates M A D star)
    (hb : 0 < v (G.b star)) (hw : 0 < u (G.w star)) :
    Optimal G v u d star := by
  classical
  let Z := Pair G v u star
  let S := Fin (d+1) × Z
  let L := A (G.b star)
  let H := D (G.w star)
  let base (z : S) : Fin (d+1) × R :=
    (z.1, Classical.choose (cov z.1 star (L.key z.2.1, H.key z.2.2)))
  have baseSpec (z : S) : M.atEdge (base z) star = (L.key z.2.1, H.key z.2.2) :=
    Classical.choose_spec (cov z.1 star _)
  let C (r : Fin (d+1) × R) := cost M A D star r
  let idx (z : S) := L.off z.2.1 * H.size (H.key z.2.2) + H.off z.2.2
  have inside (z : S) : idx z < C (base z) := by
    have h := (pack ((⟨L.off z.2.1,L.bound _⟩ : Fin (L.size (L.key z.2.1))),
      (⟨H.off z.2.2,H.bound _⟩ : Fin (H.size (H.key z.2.2))))).isLt
    have h1 : M.black (base z) (G.b star) = L.key z.2.1 := congrArg Prod.fst (baseSpec z)
    have h2 : M.white (base z) (G.w star) = H.key z.2.2 := congrArg Prod.snd (baseSpec z)
    unfold C cost
    rw [h1,h2]
    exact h
  have reach (t : Fin (d+1)) (r : R) (k : Nat) (hk : k < C (t,r)) :
      ∃ z : Z, base (t,z) = (t,r) ∧ idx (t,z) = k := by
    let x := M.black (t,r) (G.b star)
    let y := M.white (t,r) (G.w star)
    let ij := unpair (H.pos y) (⟨k,hk⟩ : Fin (L.size x * H.size y))
    let z : Z := (L.sym x ij.1.val, H.sym y ij.2.val)
    have hx : L.key z.1 = x := L.project _ _ ij.1.isLt
    have hy : H.key z.2 = y := H.project _ _ ij.2.isLt
    refine ⟨z, Prod.ext rfl (exactly t star ?_), ?_⟩
    · have h := baseSpec (t,z)
      change M.atEdge (base (t,z)) star = (L.key z.1, H.key z.2) at h
      rw [hx,hy] at h
      exact h
    · change L.off z.1 * H.size (H.key z.2) + H.off z.2 = k
      rw [hy, show L.off z.1 = ij.1.val from L.index _ _ ij.1.isLt,
          show H.off z.2 = ij.2.val from H.index _ _ ij.2.isLt]
      exact congrArg Fin.val (pack_unpair (H.pos y) (⟨k,hk⟩ : Fin (L.size x * H.size y)))
  let black (z : S) (b : G.B) :=
    let x := M.black (base z) b
    (A b).sym x (idx z * (A b).size x / C (base z))
  let white (z : S) (w : G.W) :=
    let y := M.white (base z) w
    (D w).sym y (idx z % (D w).size y)
  let T : Table G v u S := ⟨black,white⟩
  have proj (z : S) (e : G.E) :
      ((A (G.b e)).key (T.atEdge z e).1, (D (G.w e)).key (T.atEdge z e).2) =
      M.atEdge (base z) e := by
    apply Prod.ext
    · apply (A (G.b e)).project
      have hi := inside z
      apply (Nat.div_lt_iff_lt_mul (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)).mpr
      rw [Nat.mul_comm _ (C (base z))]
      exact Nat.mul_lt_mul_of_pos_right hi ((A _).pos _)
    · exact (D (G.w e)).project _ _ (Nat.mod_lt _ ((D _).pos _))
  apply attain edges star hb hw T
  · rintro t e ⟨a,c⟩
    let U := A (G.b e)
    let V := D (G.w e)
    obtain ⟨r,hr⟩ := cov t e (U.key a, V.key c)
    have ha : M.black (t,r) (G.b e) = U.key a := congrArg Prod.fst hr
    have hc : M.white (t,r) (G.w e) = V.key c := congrArg Prod.snd hr
    have bound := dom (t,r) e
    unfold cost at bound
    rw [ha,hc] at bound
    obtain ⟨k,hk,ki,kj⟩ := block (U.bound a) (V.bound c) bound
    obtain ⟨z,hz,iz⟩ := reach t r k hk
    refine ⟨z, ?_⟩
    change (black (t,z) (G.b e), white (t,z) (G.w e)) = (a,c)
    dsimp only [black,white]
    rw [hz,iz,ha,hc]
    exact Prod.ext ((congrArg (U.sym _) ki).trans (U.recover a))
      ((congrArg (V.sym _) kj).trans (V.recover c))
  · intro t s hts z z' e f he hf
    have same (g : G.E) (h : T.atEdge (t,z) g = T.atEdge (s,z') g) :
        M.atEdge (base (t,z)) g = M.atEdge (base (s,z')) g := by
      rw [← proj, ← proj, h]
    exact sep t s hts (base (t,z)).2 (base (s,z')).2 e f (same e he) (same f hf)

/-- A family of translated columns indexed by layer and label. -/
structure Shifts (p d : Nat) where
  put : Fin (d+1) → Fin p → Fin p → Fin p
  onto : ∀ t a z, ∃ x, put t x a = z
  inj : ∀ t a, Function.Injective (fun x => put t x a)
  recover : ∀ t s, t ≠ s → ∀ x y a b,
    put t x a = put s y a → put t x b = put s y b → a = b

/-- The field fragment used here. No field-existence axiom is introduced. -/
structure Arithmetic (p : Nat) where
  add : Fin p → Fin p → Fin p
  sub : Fin p → Fin p → Fin p
  mul : Fin p → Fin p → Fin p
  undo : ∀ a z, add (sub z a) a = z
  addCancel : ∀ a, Function.Injective (fun z => add z a)
  diff : ∀ x a b, sub (add x a) (add x b) = sub a b
  distrib : ∀ t a b, sub (mul t a) (mul t b) = mul t (sub a b)
  mulCancel : ∀ a b, a ≠ b → Function.Injective (fun t => mul t (sub a b))

def affine (F : Arithmetic p) (hd : d < p) : Shifts p d where
  put t x a := F.add x (F.mul ⟨t.val,by omega⟩ a)
  onto _ _ z := ⟨_,F.undo _ z⟩
  inj _ _ := F.addCancel _
  recover t s ts x y a b ha hb := by
    have h := congr (congrArg F.sub ha) hb
    rw [F.diff,F.diff,F.distrib,F.distrib] at h
    apply Classical.byContradiction
    intro ne
    have he := F.mulCancel a b ne h
    exact ts (Fin.ext (congrArg (@Fin.val p) he))

/-- A fully concrete alternative for cyclic modular arithmetic. It suffices
that each nonzero layer difference up to d is coprime to the modulus. -/
def UnitsThrough (p d : Nat) := ∀ i, 0 < i → i ≤ d → Nat.Coprime p i

private theorem modCancel {k a b : Nat} (unit : Nat.Coprime p k)
    (ha : a < p) (hb : b < p) (h : k*a % p = k*b % p) : a = b := by
  have aux (x y : Nat) (hx : x < p) (eq : k*x % p = k*y % p) : x ≤ y := by
    by_cases hxy : y ≤ x
    · have h₁ := Nat.div_add_mod (k*x) p
      have h₂ := Nat.div_add_mod (k*y) p
      rw [eq] at h₁
      have dvd : p ∣ k * (x-y) := by
        rw [Nat.mul_sub]
        have hsub : k*x-k*y = p*(k*x/p)-p*(k*y/p) := by omega
        rw [hsub]
        exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
      have z := Nat.mod_eq_zero_of_dvd (unit.dvd_of_dvd_mul_left dvd)
      rw [Nat.mod_eq_of_lt (by omega : x-y < p)] at z
      omega
    · omega
  exact Nat.le_antisymm (aux _ _ ha h) (aux _ _ hb h.symm)

private theorem modRecover {t s x y a b : Nat} (hu : UnitsThrough p d)
    (hs : s < t) (ht : t ≤ d) (ha : a < p) (hb : b < p)
    (e : (x + t*a)%p = (y + s*a)%p) (f : (x + t*b)%p = (y + s*b)%p) : a = b := by
  apply modCancel (hu (t-s) (by omega) (by omega)) ha hb
  obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp e
  obtain ⟨l,m,hf⟩ := Nat.mod_eq_mod_iff.mp f
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨i+m,j+l,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.sub_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right a (Nat.le_of_lt hs)
  have := Nat.mul_le_mul_right b (Nat.le_of_lt hs)
  omega

def cyclic (hp : 0 < p) (hu : UnitsThrough p d) : Shifts p d where
  put t x a := ⟨(x.val + t.val*a.val)%p,Nat.mod_lt _ hp⟩
  onto t a z := by
    let v := t.val*a.val%p
    have hv : v < p := Nat.mod_lt _ hp
    refine ⟨⟨(z.val+p-v)%p,Nat.mod_lt _ hp⟩,Fin.ext ?_⟩
    change ((z.val+p-v)%p + t.val*a.val)%p = z.val
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
    change (z.val+p-v+v)%p = _
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
  inj t a := by
    intro x y eq
    have h := congrArg Fin.val eq
    change (x.val+t.val*a.val)%p = (y.val+t.val*a.val)%p at h
    obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
    have he : x.val%p = y.val%p := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at he
    exact Fin.ext he
  recover t s ne x y a b ha hb := by
    have he := congrArg Fin.val ha
    have hf := congrArg Fin.val hb
    change (x.val+t.val*a.val)%p = (y.val+s.val*a.val)%p at he
    change (x.val+t.val*b.val)%p = (y.val+s.val*b.val)%p at hf
    apply Fin.ext
    by_cases h : s.val < t.val
    · exact modRecover hu h (by omega) a.isLt b.isLt he hf
    · exact modRecover hu (by omega) (by omega) a.isLt b.isLt he.symm hf.symm

structure Labels (G : Graph) (p q : Nat) where
  left : G.B → Fin p
  right : G.W → Fin q
  unique : ∀ e f, left (G.b e) = left (G.b f) → right (G.w e) = right (G.w f) → e = f

def build (L : Labels G p q) (P : Shifts p d) (Q : Shifts q d) :
    Base G p q d (Fin p × Fin q) where
  black z b := P.put z.1 z.2.1 (L.left b)
  white z w := Q.put z.1 z.2.2 (L.right w)

theorem baseLaws (L : Labels G p q) (P : Shifts p d) (Q : Shifts q d) :
    Covers (build L P Q) ∧ Exact (build L P Q) ∧ Separates (build L P Q) := by
  refine ⟨?_,?_,?_⟩
  · rintro t e ⟨a,b⟩
    obtain ⟨x,hx⟩ := P.onto t (L.left (G.b e)) a
    obtain ⟨y,hy⟩ := Q.onto t (L.right (G.w e)) b
    exact ⟨(x,y), Prod.ext hx hy⟩
  · intro t e r s eq
    exact Prod.ext (P.inj t (L.left (G.b e)) (congrArg Prod.fst eq))
      (Q.inj t (L.right (G.w e)) (congrArg Prod.snd eq))
  · intro t s ts r r' e f he hf
    exact L.unique e f
      (P.recover t s ts r.1 r'.1 _ _ (congrArg Prod.fst he) (congrArg Prod.fst hf))
      (Q.recover t s ts r.2 r'.2 _ _ (congrArg Prod.snd he) (congrArg Prod.snd hf))

theorem multiples (edges : OtherEdge G) (M : Base G p q d R)
    (cov : Covers M) (ex : Exact M) (sep : Separates M) (hp : 0 < p) (hq : 0 < q)
    (s : G.B → Nat) (t : G.W → Nat) (hs : ∀ b, 0 < s b) (ht : ∀ w, 0 < t w)
    (e : G.E) (maximal : ∀ f, s (G.b f) * t (G.w f) ≤ s (G.b e) * t (G.w e)) :
    Optimal G (fun b => p*s b) (fun w => q*t w) d e :=
  theoremC edges M cov ex sep (fun b => equalGroups p (s b) (hs b))
    (fun w => equalGroups q (t w) (ht w)) e (fun _ f => maximal f)
    (Nat.mul_pos hp (hs _)) (Nat.mul_pos hq (ht _))

namespace Grid

variable {m : Nat}

structure Vertex (m n parity : Nat) where
  i : Nat
  j : Nat
  hi : i < m
  hj : j < n
  color : (i+j)%2 = parity
  deriving DecidableEq

def Adj (i j k l : Nat) :=
  ((i+1 = k ∨ k+1 = i) ∧ j = l) ∨ ((j+1 = l ∨ l+1 = j) ∧ i = k)

structure Edge (m n : Nat) where
  b : Vertex m n 0
  w : Vertex m n 1
  step : Adj b.i b.j w.i w.j

abbrev graph (m n : Nat) : Graph := ⟨Vertex m n 0, Vertex m n 1, Edge m n, Edge.b, Edge.w⟩

def origin (hm : 2 ≤ m) (hn : 2 ≤ n) : Edge m n :=
  ⟨⟨0,0,by omega,by omega,rfl⟩, ⟨1,0,by omega,by omega,rfl⟩, Or.inl ⟨Or.inl rfl,rfl⟩⟩

theorem other (hm : 2 ≤ m) (hn : 2 ≤ n) : OtherEdge (graph m n) := by
  let f : Edge m n :=
    ⟨⟨0,0,by omega,by omega,rfl⟩, ⟨0,1,by omega,by omega,rfl⟩, Or.inr ⟨Or.inl rfl,rfl⟩⟩
  intro e
  change ∃ g : Edge m n, g ≠ e
  by_cases h : origin hm hn = e
  · refine ⟨f,fun eq => ?_⟩
    have bad : (0 : Nat) = 1 := congrArg (fun z => z.w.i) (eq.trans h.symm)
    omega
  · exact ⟨origin hm hn,h⟩

def blackTag (b : Vertex m n 0) :=
  4*(b.i/4) + 2*((b.i+b.j)%4/2) + b.j%2

def whiteTag (w : Vertex m n 1) := 2*w.j + (w.i+w.j)%4/2

private theorem axis {i j k l : Nat} (e : Adj i j k l) :
    (j%2 = l%2 → j = l) ∧ (j%2 ≠ l%2 → i = k) := by
  unfold Adj at e
  omega

private theorem stepSum {i j k l : Nat} (e : Adj i j k l) :
    i+j+1 = k+l ∨ k+l+1 = i+j := by unfold Adj at e; omega

private theorem direction {a b c d : Nat}
    (x : a+1 = b ∨ b+1 = a) (y : c+1 = d ∨ d+1 = c)
    (r : a%4 = c%4) (s : b%4 = d%4) : a+d = c+b := by omega

private theorem locate {i i' j : Nat} (r : (i+j)%4 = (i'+j)%4)
    (h : i/4 = i'/4) : i = i' := by
  obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp r
  have rem : i%4 = i'%4 := Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩
  omega

private theorem coords {i j k l i' j' k' l' : Nat}
    (e : Adj i j k l) (f : Adj i' j' k' l')
    (r : (i+j)%4 = (i'+j')%4) (s : j%2 = j'%2)
    (t : (k+l)%4 = (k'+l')%4) (b : i/4 = i'/4) (w : l = l') :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  have delta := direction (stepSum e) (stepSum f) r t
  have same : j = j' := by
    by_cases hv : j%2 = l%2
    · exact ((axis e).1 hv).trans (w.trans ((axis f).1 (s.symm.trans
        (hv.trans (congrArg (· % 2) w)))).symm)
    · have h1 := (axis e).2 hv
      have h2 := (axis f).2 (by rw [← s, ← w]; exact hv)
      clear e f r t s b hv
      omega
  subst j'
  have hi := locate r b
  exact ⟨hi,rfl,by clear e f r t s b; omega,w⟩

theorem recover (e f : Edge m n) (h : blackTag e.b = blackTag f.b)
    (g : whiteTag e.w = whiteTag f.w) : e = f := by
  have a := e.b.color
  have b := f.b.color
  have c := e.w.color
  have d := f.w.color
  unfold blackTag at h
  unfold whiteTag at g
  obtain ⟨hi,hj,hk,hl⟩ := coords e.step f.step (by omega) (by omega) (by omega)
    (by omega) (by omega)
  cases e with
  | mk eb ew _ =>
    cases f with
    | mk fb fw _ =>
      cases eb
      cases fb
      cases ew
      cases fw
      simp only at hi hj hk hl
      subst_vars
      rfl

/-- Equation (2), using a sparse encoding instead of sorting the labels. -/
def labels (hp : 4*((m+3)/4) ≤ p) (hq : 2*n ≤ q) : Labels (graph m n) p q where
  left b := ⟨blackTag b, by have h : Vertex.i (m:=m) (n:=n) (parity:=0) b < m := Vertex.hi b; unfold blackTag; omega⟩
  right w := ⟨whiteTag w, by have h : Vertex.j (m:=m) (n:=n) (parity:=1) w < n := Vertex.hj w; unfold whiteTag; omega⟩
  unique e f h g := recover e f (congrArg Fin.val h) (congrArg Fin.val g)

/-- Theorem A, allowing independent choices of field or cyclic shifts. -/
theorem theoremA (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : 4*((m+3)/4) ≤ p) (hq : 2*n ≤ q) (P : Shifts p d) (Q : Shifts q d) :
    Optimal (graph m n) (fun _ => p) (fun _ => q) d (origin hm hn) := by
  obtain ⟨cov,_,sep⟩ := baseLaws (labels hp hq) P Q
  exact attain (other hm hn) (origin hm hn) (by omega) (by omega) _ cov sep

theorem modularGrid (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : 4*((m+3)/4) ≤ p) (hq : 2*n ≤ q) (up : UnitsThrough p d) (uq : UnitsThrough q d) :
    Optimal (graph m n) (fun _ => p) (fun _ => q) d (origin hm hn) :=
  theoremA hm hn hp hq (cyclic (by omega) up) (cyclic (by omega) uq)

/-- Primality in the divisor formulation. -/
def PrimeModulus (n : Nat) :=
  1 < n ∧ ∀ k : Nat, k ∣ n → k = 1 ∨ k = n

theorem primeUnits (pr : PrimeModulus p) (hd : d < p) : UnitsThrough p d := by
  intro i pos hi
  change p.gcd i = 1
  rcases pr.2 _ (Nat.gcd_dvd_left p i) with h|h
  · exact h
  · have div := Nat.gcd_dvd_right p i
    rw [h] at div
    have := Nat.le_of_dvd pos div
    omega

/-- No external field data are needed for arbitrary prime moduli. -/
theorem primeGrid (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : 4*((m+3)/4) ≤ p) (hq : 2*n ≤ q)
    (pp : PrimeModulus p) (pq : PrimeModulus q) (dp : d < p) (dq : d < q) :
    Optimal (graph m n) (fun _ => p) (fun _ => q) d (origin hm hn) :=
  modularGrid hm hn hp hq (primeUnits pp dp) (primeUnits pq dq)

theorem mixedGrid (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 4*((m+3)/4) ≤ p) (hq : 2*n ≤ q)
    (P : Shifts p d) (Q : Shifts q d)
    (s : Vertex m n 0 → Nat) (t : Vertex m n 1 → Nat)
    (hs : ∀ b, 0 < s b) (ht : ∀ w, 0 < t w) (e : Edge m n)
    (maximal : ∀ f : Edge m n, s f.b * t f.w ≤ s e.b * t e.w) :
    Optimal (graph m n) (fun b => p*s b) (fun w => q*t w) d e := by
  obtain ⟨cov,ex,sep⟩ := baseLaws (labels hp hq) P Q
  exact multiples (other hm hn) _ cov ex sep (by omega) (by omega) s t hs ht e maximal

end Grid

def singletonGroups (p : Nat) : Groups p p where
  size _ := 1
  pos _ := by decide
  key x := x
  off _ := 0
  sym x _ := x
  bound _ := by decide
  recover _ := rfl
  project _ _ _ := rfl
  index _ _ h := by omega

def retype {a c : Nat} (P : Groups p a) (h : a = c) : Groups p c := h ▸ P

theorem size_retype {a c : Nat} (P : Groups p a) (h : a = c) (x : Fin p) :
    (retype P h).size x = P.size x := by subst c; rfl

/-- Expand just the two endpoints of one edge. Other vertices keep singleton
groups. This discharges (5) also for nonuniform partitions. -/
def single {V : Type} [DecidableEq V] {a : Nat} (v : V) (P : Groups p a)
    (b : V) : Groups p (if b = v then a else p) := by
  exact if h : b = v then retype P (if_pos h).symm
    else retype (singletonGroups p) (if_neg h).symm

private theorem single_max {V : Type} [DecidableEq V] {a : Nat} (v : V) (P : Groups p a)
    (x : (b : V) → Fin p) (b : V) :
    (single v P b).size (x b) ≤ (single v P v).size (x v) := by
  by_cases h : b = v
  · subst b; exact Nat.le_refl _
  · have h1 : (single v P b).size (x b) = 1 := by
      unfold single
      rw [dif_neg h,size_retype]
      rfl
    rw [h1]
    exact (single v P v).pos _

theorem endpoints [DecidableEq G.B] [DecidableEq G.W]
    (edges : OtherEdge G) (M : Base G p q d R)
    (cov : Covers M) (ex : Exact M) (sep : Separates M) (e : G.E)
    {a c : Nat} (ha : 0 < a) (hc : 0 < c) (P : Groups p a) (Q : Groups q c) :
    Optimal G (fun b => if b = G.b e then a else p)
      (fun w => if w = G.w e then c else q) d e := by
  apply theoremC edges M cov ex sep (single (G.b e) P) (single (G.w e) Q) e
  · intro r f
    exact Nat.mul_le_mul (single_max _ _ (M.black r) _) (single_max _ _ (M.white r) _)
  · simpa using ha
  · simpa using hc

namespace Examples
open Grid

/-- The nonzero symbols 1, α, 1+α of F4 are consecutive powers of α. -/
def add4 (x y : Fin 4) := Fin.ofNat 4 (x.val ^^^ y.val)
def mul4 (x y : Fin 4) : Fin 4 :=
  if x = 0 ∨ y = 0 then 0 else Fin.ofNat 4 ((x.val+y.val-2)%3+1)

def field4 : Arithmetic 4 where
  add := add4
  sub := add4
  mul := mul4
  undo := by decide +kernel
  addCancel := by unfold Function.Injective; decide +kernel
  diff := by decide +kernel
  distrib := by decide +kernel
  mulCancel := by unfold Function.Injective; decide +kernel

def mod3 : Shifts 3 2 := cyclic (by decide) (by
  intro i h k
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide)

private def smallB (b : Vertex 3 3 0) := blackTag b - 1
private def smallW (w : Vertex 3 3 1) := 2*((w.i+w.j)%4/2) + w.j%2

private theorem black_unique (a b : Vertex 3 3 0) (h : smallB a = smallB b) :
    blackTag a = blackTag b := by
  have bound (z : Vertex 3 3 0) : blackTag z ≠ 1 := by
    have := z.hi
    have := z.hj
    have := z.color
    unfold blackTag
    omega
  have := bound a
  have := bound b
  unfold smallB at h
  omega

private theorem white_unique (a b : Vertex 3 3 1) (h : smallW a = smallW b) :
    whiteTag a = whiteTag b := by
  have := a.hi
  have := a.hj
  have := b.hi
  have := b.hj
  have := a.color
  have := b.color
  unfold smallW at h
  unfold whiteTag
  omega

def compact : Labels (graph 3 3) 3 4 where
  left b := ⟨smallB b, by
    have h : Vertex.i (m:=3) (n:=3) (parity:=0) b < 3 := Vertex.hi b
    unfold smallB blackTag
    omega⟩
  right w := ⟨smallW w,by unfold smallW; omega⟩
  unique e f h g := recover e f (black_unique _ _ (congrArg Fin.val h))
    (white_unique _ _ (congrArg Fin.val g))

def baseTable := build compact mod3 (affine field4 (by decide))
def star : Edge 3 3 :=
  ⟨⟨0,0,by decide,by decide,rfl⟩,⟨0,1,by decide,by decide,rfl⟩,Or.inr ⟨Or.inl rfl,rfl⟩⟩

theorem small36 : Optimal (graph 3 3) (fun _ => 3) (fun _ => 4) 2 star := by
  obtain ⟨cov,_,sep⟩ := baseLaws compact mod3 (affine field4 (by decide))
  exact attain (other (by decide) (by decide)) star (by decide) (by decide) baseTable cov sep

def seven : Groups 3 7 where
  size x := if x.val = 0 then 3 else 2
  pos _ := by split <;> decide
  key z := ⟨(z.val-1)/2,by omega⟩
  off z := z.val - (2*((z.val-1)/2) + min ((z.val-1)/2) 1)
  sym x i := ⟨(2*x.val + min x.val 1 + i)%7,by omega⟩
  bound _ := by dsimp only; split <;> omega
  recover _ := by apply Fin.ext; dsimp only; omega
  project _ _ h := by apply Fin.ext; dsimp only; split at h <;> omega
  index _ _ h := by dsimp only; split at h <;> omega

def five : Groups 4 5 where
  size x := if x.val = 0 then 2 else 1
  pos _ := by split <;> decide
  key z := ⟨z.val-1,by omega⟩
  off z := z.val - (z.val-1 + min (z.val-1) 1)
  sym x i := ⟨(x.val + min x.val 1 + i)%5,by omega⟩
  bound _ := by dsimp only; split <;> omega
  recover _ := by apply Fin.ext; dsimp only; omega
  project _ _ h := by apply Fin.ext; dsimp only; split at h <;> omega
  index _ _ h := by dsimp only; split at h <;> omega

/-- The level matrix in examples/split.json. The distinguished edge is
(0,0)--(0,1), with 7 and 5 levels, and the fault budget is 2. -/
theorem split105 :
    Optimal (graph 3 3) (fun b => if (b : Vertex 3 3 0) = star.b then 7 else 3)
      (fun w => if (w : Vertex 3 3 1) = star.w then 5 else 4) 2 star := by
  obtain ⟨cov,ex,sep⟩ := baseLaws compact mod3 (affine field4 (by decide))
  exact endpoints (G:=graph 3 3) (other (by decide) (by decide)) baseTable
    cov ex sep star (by decide) (by decide) seven five

end Examples

#print axioms lower
#print axioms layerCriterion
#print axioms theoremC
#print axioms Grid.theoremA
#print axioms Grid.modularGrid
#print axioms Grid.primeGrid
#print axioms Grid.mixedGrid
#print axioms Examples.small36
#print axioms Examples.split105

end GridMDA
