import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F E : Lin} [Tensor F] [Tensor E] [ValuedField E] {k : SubField F} {S : Set Site} {N A N' A' : F.Sub Unit} {M M' : E.Mod Unit}

variable (F E) in
def LatticeSystem.setoid : Setoid (F.Sub Unit × F.Sub Unit × E.Mod Unit) where
  r p q := ∃ g, perm g p.1 = q.1 ∧ perm g p.2.1 = q.2.1 ∧ move g p.2.2 = q.2.2
  iseqv := ⟨fun _ => ⟨1, by simp [perm_one]⟩, fun ⟨g, a, b, c⟩ => ⟨g⁻¹, by simp [← a, ← b, ← c]⟩,
    fun ⟨g, a, b, c⟩ ⟨h, d, e, f⟩ => ⟨h * g, by rw [perm_mul, a, d], by rw [perm_mul, b, e], by rw [move_mul, c, f]⟩⟩

variable (F E) in
def LatticeSystem : Type := Quotient (LatticeSystem.setoid F E)

def latticeSystemMk (N A : F.Sub Unit) (M : E.Mod Unit) : LatticeSystem F E := Quotient.mk _ (N, A, M)

theorem latticeSystemMk_eq_iff : latticeSystemMk N A M = latticeSystemMk N' A' M' ↔ ∃ g, perm g N = N' ∧ perm g A = A' ∧ move g M = M' := Quotient.eq

@[simp] theorem latticeSystemMk_perm (g) : latticeSystemMk (perm g N) (perm g A) (move g M) = latticeSystemMk N A M := (latticeSystemMk_eq_iff.2 ⟨g, rfl, rfl, rfl⟩).symm

namespace LatticeSystem

theorem exists_rep (X : LatticeSystem F E) : ∃ N A M, latticeSystemMk N A M = X := Quotient.inductionOn X fun p => ⟨p.1, p.2.1, p.2.2, rfl⟩

theorem exists_sites (N A : F.Sub Unit) (M : E.Mod Unit) : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A ∧ Lies S M :=
  let ⟨_, s, n, a⟩ := Sys.exists_sites N A
  let ⟨_, t, m⟩ := exists_lies M
  ⟨_, s.union t, On.inl n, On.inl a, Lies.inr m⟩

theorem exists_off (X : LatticeSystem F E) (c : S.Countable) :
    ∃ (N A M : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ Lies T M ∧ latticeSystemMk N A M = X := by
  obtain ⟨N, A, M, rfl⟩ := X.exists_rep
  obtain ⟨T, t, n, a, m⟩ := exists_sites N A M
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, _, t.image g, d, On.image n g, On.image a g, Lies.image m g, latticeSystemMk_perm g⟩

theorem exists_mul (X Y : LatticeSystem F E) : ∃ Z : LatticeSystem F E, ∀ S N A M N' A' M', On S N → On S A → Lies S M → On Sᶜ N' → On Sᶜ A' → Lies Sᶜ M' →
    latticeSystemMk N A M = X → latticeSystemMk N' A' M' = Y → Z = latticeSystemMk (N ⊓ N') (A ⊔ A') (M * M') := by
  obtain ⟨P, B, L, rfl⟩ := X.exists_rep
  obtain ⟨T, t, p, b, l⟩ := exists_sites P B L
  obtain ⟨P', B', L', T', t', d, p', b', l', rfl⟩ := Y.exists_off t
  refine ⟨latticeSystemMk (P ⊓ P') (B ⊔ B') (L * L'), fun S N A M N' A' M' n a m n' a' m' e e' => ?_⟩
  obtain ⟨g, rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 e.symm
  obtain ⟨h, rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 e'.symm
  rw [on_perm] at n a n' a'; rw [lies_move] at m m'
  obtain ⟨u, q, q'⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  refine latticeSystemMk_eq_iff.2 ⟨u, ?_, ?_, ?_⟩
  · rw [Hom.map_inf, On.congr (On.inter p n) q, On.congr (On.inter p' n') q']
  · rw [Hom.map_sup, On.congr (On.inter b a) q, On.congr (On.inter b' a') q']
  · rw [move_mul_eq, Lies.congr (Lies.inter l m) q, Lies.congr (Lies.inter l' m') q']

@[irreducible] def mul (X Y : LatticeSystem F E) : LatticeSystem F E := (exists_mul X Y).choose

instance instMul : Mul (LatticeSystem F E) := ⟨mul⟩

instance instOne : One (LatticeSystem F E) := ⟨latticeSystemMk ⊤ ⊥ (ball 0)⟩

theorem one_def : (1 : LatticeSystem F E) = latticeSystemMk ⊤ ⊥ (ball 0) := rfl

theorem _root_.SteinbergRankThree.Gauss.latticeSystemMk_mul (n : On S N) (a : On S A) (m : Lies S M) (n' : On Sᶜ N') (a' : On Sᶜ A') (m' : Lies Sᶜ M') :
    latticeSystemMk N A M * latticeSystemMk N' A' M' = latticeSystemMk (N ⊓ N') (A ⊔ A') (M * M') := by
  change mul _ _ = _
  unfold mul
  exact (exists_mul (latticeSystemMk N A M) (latticeSystemMk N' A' M')).choose_spec S _ _ _ _ _ _ n a m n' a' m' rfl rfl

theorem exists_pair (X Y : LatticeSystem F E) : ∃ N A M N' A' M' S, On S N ∧ On S A ∧ Lies S M ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ Lies Sᶜ M' ∧
    latticeSystemMk N A M = X ∧ latticeSystemMk N' A' M' = Y := by
  obtain ⟨N, A, M, rfl⟩ := X.exists_rep
  obtain ⟨S, s, n, a, m⟩ := exists_sites N A M
  obtain ⟨N', A', M', T, -, d, n', a', m', rfl⟩ := Y.exists_off s
  exact ⟨_, _, _, _, _, _, S, n, a, m, On.compl n' d, On.compl a' d, Lies.compl m' d, rfl, rfl⟩

protected theorem mul_comm (X Y : LatticeSystem F E) : X * Y = Y * X := by
  obtain ⟨N, A, M, N', A', M', S, n, a, m, n', a', m', rfl, rfl⟩ := exists_pair X Y
  rw [latticeSystemMk_mul n a m n' a' m', latticeSystemMk_mul n' a' m', inf_comm, sup_comm, mul_comm] <;> rwa [compl_compl]

protected theorem mul_one (X : LatticeSystem F E) : X * 1 = X := by
  obtain ⟨N, A, M, rfl⟩ := X.exists_rep
  obtain ⟨S, -, n, a, m⟩ := exists_sites N A M
  simp [one_def, latticeSystemMk_mul n a m (Class.top _) (Class.bot _) (lies_ball ..)]

instance : CommMonoid (LatticeSystem F E) where
  mul_comm := LatticeSystem.mul_comm
  mul_one := LatticeSystem.mul_one
  one_mul X := (LatticeSystem.mul_comm ..).trans X.mul_one
  mul_assoc X Y Z := by
    obtain ⟨N, A, M, rfl⟩ := X.exists_rep
    obtain ⟨S, s, n, a, m⟩ := exists_sites N A M
    obtain ⟨N', A', M', T, t, d, n', a', m', rfl⟩ := Y.exists_off s
    obtain ⟨P, B, L, U, -, e, p, b, l, rfl⟩ := Z.exists_off (s.union t)
    rw [latticeSystemMk_mul n a m, latticeSystemMk_mul n' a' m', latticeSystemMk_mul n a m, latticeSystemMk_mul (S := S ∪ T), inf_assoc, sup_assoc, mul_assoc] <;> sites

def toSys : LatticeSystem F E →* Sys F where
  toFun := Quotient.lift (s := LatticeSystem.setoid F E) (fun p => sys p.1 p.2.1) fun _ _ ⟨g, a, b, _⟩ => sys_eq_iff.2 ⟨g, a, b⟩
  map_one' := rfl
  map_mul' X Y := by
    obtain ⟨N, A, M, N', A', M', S, n, a, m, n', a', m', rfl, rfl⟩ := exists_pair X Y
    rw [latticeSystemMk_mul n a m n' a' m']; exact (sys_mul n a n' a').symm

@[simp] theorem toSys_latticeSystemMk : toSys (latticeSystemMk N A M) = sys N A := rfl

variable (e : Maass.PPoint k E)

def plain (X : Sys F) : LatticeSystem F E := latticeSystemMk X.source X.kernel (lat (e X.source))

theorem plain_sys (n : k N) : plain e (sys N A) = latticeSystemMk N A (lat (e N)) := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm N A
  rw [plain, a, b, e.map_perm g n, ← move_lat, latticeSystemMk_perm]

@[simp] theorem toSys_plain (X : Sys F) : toSys (plain e X) = X := by simp [plain]

@[simp] theorem plain_one : plain e (1 : Sys F) = 1 := by simp [Sys.one_def, plain_sys e k.top, one_def]

theorem plain_mul {X Y : Sys F} (x : X.Over k ⊤) (y : Y.Over k ⊤) : plain e (X * Y) = plain e X * plain e Y := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  have x := Sys.source_mem_sys.1 x.source; have y := Sys.source_mem_sys.1 y.source
  have m := e.on x n; have m' := e.on y n'
  rw [sys_mul n a n' a', plain_sys e x, plain_sys e y, plain_sys e (k.inf x y), latticeSystemMk_mul n a (lies_lat.2 m) n' a' (lies_lat.2 m'), lat_mul_lat,
    e.map_inf_of_indep x y (by sites)]

def Good (X : LatticeSystem F E) : Prop := ∃ N A M, latticeSystemMk N A M = X ∧ (sys N A).Over k ⊤ ∧ M ≤ lat (e N) ∧ lat (e N) ≲ M

variable {e}

theorem good_iff : Good e (latticeSystemMk N A M) ↔ (sys N A).Over k ⊤ ∧ M ≤ lat (e N) ∧ lat (e N) ≲ M := by
  refine ⟨fun ⟨P, B, L, h, o, l, t, w⟩ => ?_, fun h => ⟨_, _, _, rfl, h⟩⟩
  obtain ⟨g, rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 h
  rw [sys_perm, e.map_perm g (Sys.source_mem_sys.1 o.source), ← move_lat]
  exact ⟨o, (move g).mono l, t, by simpa only [move_twist] using (move g).mono w⟩

theorem Good.over {X : LatticeSystem F E} : Good e X → X.toSys.Over k ⊤ := fun ⟨_, _, _, h, o, _⟩ => h ▸ o

theorem good_plain {X : Sys F} (x : X.Over k ⊤) : Good e (plain e X) := good_iff.2 ⟨by simpa, le_rfl, by within⟩

theorem Good.mul {X Y : LatticeSystem F E} (x : Good e X) (y : Good e Y) : Good e (X * Y) := by
  obtain ⟨N, A, M, N', A', M', S, n, a, m, n', a', m', rfl, rfl⟩ := exists_pair X Y
  obtain ⟨o, l, w⟩ := good_iff.1 x; obtain ⟨o', l', w'⟩ := good_iff.1 y
  have x := Sys.source_mem_sys.1 o.source; have y := Sys.source_mem_sys.1 o'.source
  have := e.on x n; have := e.on y n'
  rw [latticeSystemMk_mul n a m n' a' m', good_iff, ← sys_mul n a n' a', e.map_inf_of_indep x y (by sites), ← lat_mul_lat]
  exact ⟨o.mul o', mul_le_mul_of_apart l l', w.mul w'⟩

theorem Good.pow {X : LatticeSystem F E} (x : Good e X) (m : ℕ) : Good e (X ^ m) := by
  induction m with
  | zero => simpa using good_plain (e := e) (x.over.pow 0)
  | succ m h => exact pow_succ X m ▸ h.mul x

end LatticeSystem

def cutLat (θ : ℝ) (N I : E.Sub Unit) : E.Mod Unit := lat I ⊔ twist θ (lat N)

end SteinbergRankThree.Gauss
