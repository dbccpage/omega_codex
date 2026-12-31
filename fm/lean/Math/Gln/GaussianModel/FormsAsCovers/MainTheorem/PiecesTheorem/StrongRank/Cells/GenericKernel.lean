import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.LocalRingModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedPoleRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Matrix Finset Summit.Prime.Strong Model.Over Tests.Filtration

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ρ α β γ K : Type} [OpField K] [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] [Fintype β]
  {deg : ρ → Deg H} {a b u o : Deg H} {R Q : Inner Y H A} {h : B.SplitsAt tripleUltrafilter} {p : Q.Poles h} {T : Set Site}

theorem copy_mul (g : 𝔖) (M : Matrix α β K) (N : Matrix β γ K) : g • (M * N) = g • M * g • N := Matrix.ext fun _ _ => by simp only [Matrix.smul_apply, mul_apply, smul_sum, smul_mul']

theorem lies_mul {M : Matrix α β K} {N : Matrix β γ K} (x : Lies T M) (y : Lies T N) : Lies T (M * N) :=
  (lies_prod (x := M) (y := N) |>.2 ⟨x, y⟩).of fun g e => (copy_mul ..).trans (congrArg (fun p => p.1 * p.2) e)

theorem lies_scalar (y : Subring.center Y.Ring) (J : Joins a b fun _ => y.1) : Lies B.rows (Q.act a b fun _ => y) := by
  simpa using Q.lies (S := ∅) J (.of_fixed fun g => funext fun _ => central_fixed g y)

theorem Poles.Fraction.smul {g : 𝔖} (f : ∀ t ∈ B.rows, g t = t) (cv : Cvx b.1) {M} : p.Fraction a b M → p.Fraction a b (g • M) := fun ⟨ring, one, u, y, s, k, J, e⟩ => by
  obtain ⟨g', turn⟩ := Q.exists_perm f
  refine ⟨fun x z => ?_, (congrArg (· * g • M) ((lies_scalar 1 (.one cv)).fixed f)).symm.trans ((copy_mul ..).symm.trans (congrArg _ one)), u, y, g' • s, k,
    ⟨J.1, J.2, fun q => Y.hasSwaps.copy g' (J.3 q)⟩, by rw [Q.smul J f turn, ← e, copy_mul, (lies_scalar y (Poles.joins k cv)).fixed f]⟩
  obtain ⟨loc, v, e, k⟩ := Q.mem_ring.1 (ring x z)
  rw [Matrix.smul_apply, Q.mem_ring, _root_.map_smul]
  exact ⟨loc.smul g, g • v, by rw [e, UltraPower.smul_mk]; rfl, fun q t n => (_root_.map_smul ..).trans (congrArg _ (k q t n))⟩

def largest {n : Deg H → ℕ} (C : Weak.Cone K Y n) (Z : ∀ b, Submodule Kᵐᵒᵖ (Fin (n b) → K)) : Generic.Part C.module :=
  ⟨fun a => ⨅ (b : Deg H) (q : Cvx b.1) (s) (k : s ∈ Y.all.sec ↑(b - a)), (Z b).comap (C.val q ∘ₗ C.step k), fun a b x k v l => by
    simp only [Submodule.mem_comap, Submodule.mem_iInf, C.act_eq k] at l ⊢
    exact fun _ q _ n => (congrArg (C.val q · ∈ _) (C.step_step (value_mem k) n v)).mpr (l _ q _ (Y.all.mul_mem_sub (value_mem k) n))⟩

namespace Folding
variable (F : Q.Folding deg)

theorem row_unit (i) : F.row i * Q.act (deg i) (deg i) 1 = F.row i := Matrix.ext fun _ a => by
  have e := congrFun₂ (show F.U * Q.block deg 1 = F.U by rw [← F.VU, ← Matrix.mul_assoc, F.UV, Matrix.one_mul]) () ⟨i, a⟩
  have z (l) : Q.act (deg i) (deg l) 0 = 0 := (F.tile_fold 0 l i).symm.trans (by rw [map_zero, map_zero])
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun l n => by simp [Inner.block, n, z]] at e
  simpa [Inner.block, Matrix.mul_apply, row] using e

theorem lies_row (i) : Lies B.rows (F.row i) := F.lies.of fun _ e => Matrix.ext fun _ _ => congrFun₂ (congrArg (·.1) e) _ _

theorem lies_col (i) : Lies B.rows (F.col i) := F.lies.of fun _ e => Matrix.ext fun _ _ => congrFun₂ (congrArg (·.2) e) _ _

variable (p T) in
def fractionRows (a : Deg H) : Set (Matrix Unit (Fin (Q.n a)) (Op A.L)) := {G | ∃ i M, p.Fraction a (deg i) M ∧ Lies Tᶜ M ∧ F.row i * M = G}

variable {F}

theorem mul_act_mem_probes {G s} (J : Joins a b s) (l : Lies Tᶜ (Q.act a b s)) : G ∈ F.fractionRows p T b → G * Q.act a b s ∈ F.fractionRows p T a := by
  rintro ⟨i, M, ⟨ring, one, u, y, t, k, j, e⟩, off, rfl⟩
  exact ⟨i, _, ⟨mul_mem ring (act_mem J), by rw [← Matrix.mul_assoc, one], u, y, _, k, j.mul J, by rw [← Matrix.mul_assoc, e, Q.mul J j]⟩, lies_mul off l, (Matrix.mul_assoc ..).symm⟩

theorem fractionRow_div {w} (out : B.rows ⊆ Tᶜ) (n : p.Mem u w) {G} : G ∈ F.fractionRows p T a → ∃ G' ∈ F.fractionRows p T (a + u), (G' * Q.act a (a + u) fun _ => w) = G := by
  rintro ⟨i, M, ⟨ring, one, v, y, t, k, j, e⟩, off, rfl⟩
  have cv := F.isConvex i; have x := Poles.joins n j.1
  have j' : Joins (a + u) (deg i + (v + u)) t := add_assoc (deg i) v u ▸ j.twist (p.isConvex n)
  have x' : Joins (deg i + v) (deg i + (v + u)) fun _ => w.1 := add_assoc (deg i) v u ▸ Poles.joins n j.2
  obtain ⟨⟨M', f, e'⟩, ⟨W, -, left, -⟩, W', -, -, right⟩ := And.intro (Poles.exists_fraction (p.mul k n) cv j') (And.intro (p.inv (p.mul k n) cv) (p.inv n j.1))
  have val : M' = W * Q.act _ _ t := by rw [← e', ← Matrix.mul_assoc, left, f.one]
  have key : (M' * Q.act a (a + u) fun _ => w) = M := by
    rw [val, Matrix.mul_assoc, Q.mul x j', show (t * fun _ => w.1) = (fun _ => w.1) * t from funext fun _ => Subring.mem_center_iff.1 w.2 _, ← Q.mul j x', ← e,
      ← Matrix.mul_assoc (Q.act _ _ fun _ => w.1), Q.mul (Poles.joins k cv) x', ← Matrix.mul_assoc]
    exact (congrArg (· * M) left).trans one
  have last : M' * Q.act (a + u) (a + u) 1 = M' := by rw [val, Matrix.mul_assoc, Q.mul (.one x.2) j', mul_one]
  refine ⟨_, ⟨i, M', f, (lies_prod (x := M) (y := (Q.act a (a + u) fun _ => w, Q.act (a + u) (a + u) 1)) |>.2
    ⟨off, lies_prod.2 ⟨(lies_scalar w x).mono out, (lies_scalar 1 (.one x.2)).mono out⟩⟩).of fun g e => ?_, rfl⟩, by rw [Matrix.mul_assoc, key]⟩
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  nth_rw 1 [← last, copy_mul, e.2.2, ← right, ← Matrix.mul_assoc, ← e.2.1, ← copy_mul, key, e.1, ← key, Matrix.mul_assoc, right, last]

variable (F p T) (π : R.Map Q) (cv : Cvx o.1) (J : Site ↪ Site) (z : Op A.L)

def zeros (a : Deg H) : Submodule (Op A.L)ᵐᵒᵖ (Fin (R.n a) → Op A.L) := ⨅ G ∈ F.fractionRows p T a, (Mx.lin ((z • G * π.app a))).ker

variable {F p T π z} in
theorem mem_zeros {v} : v ∈ F.zeros p T π z a ↔ ∀ G ∈ F.fractionRows p T a, (z • G * π.app a) *ᵥ v = 0 := by simp [zeros]

def generic : Generic.Part ((R.twist cv).nearCone J).module :=
  largest ((R.twist cv).nearCone J) fun b => F.zeros p T π z (b + o)

variable {F p T π cv J z} (out : B.rows ⊆ Tᶜ) (far : ∀ t, Q.site (J t) ∉ T)

theorem smul_mul_app_mulVec_act {s} (j : Joins a b s) (G : Matrix Unit (Fin (Q.n b)) (Op A.L)) (v) :
    (z • G * π.app b) *ᵥ (R.act a b s) *ᵥ v = (z • (G * Q.act a b s) * π.app a) *ᵥ v := by
  rw [mulVec_mulVec, Matrix.mul_assoc, π.comm j]; simp only [Matrix.smul_mul, Matrix.mul_assoc]

include out far in
theorem mem_generic (q : Cvx a.1) {v} : v ∈ (F.generic p T π cv J z).row a ↔ ((R.twist cv).nearCone J).val q v ∈ F.zeros p T π z (a + o) := by
  simp only [generic, largest, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
  refine ⟨fun l => (congrArg (· ∈ _) (Weak.Cone.val_eq ..)).mp (l a q 1 (Y.all.one_mem_sub a)), fun l b r s k => mem_zeros.2 fun G m => ?_⟩
  have j := Joins.twist (s := fun _ => moveHom J s) ⟨q, r, fun _ => move_mem J k⟩ cv
  rw [Weak.Cone.val_step _ q r k]
  exact (smul_mul_app_mulVec_act j ..).trans (mem_zeros.1 l _ (mul_act_mem_probes j ((Q.lies j (lies_pi.2 fun _ => lies_move J (Nominal.lies s))).mono
    (Set.union_subset out (by rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩; exact far t))) m))

include out in
theorem generic_of_step {w} (n : p.Mem u w) {v} (l : Pole.step _ a (a + u) w.1 v ∈ (F.generic p T π cv J z).row _) : v ∈ (F.generic p T π cv J z).row a := by
  have one a : w.1 ∈ Y.all.sec ↑(a + u - a) := mem_step (p.sec n) a
  simp only [generic, largest, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply, Pole.step, Weak.Cone.act_eq _ (of_mem ..), value_of (one a)] at l ⊢
  refine fun b q s k => mem_zeros.2 fun G m => ?_
  have r := Weak.Cone.up (p.isConvex n) q
  specialize l (b + u) r s (mem_shift k u)
  rw [ModuleCat.hom_ofHom, Weak.Cone.step_step] at l
  simp only [Subring.mem_center_iff.1 w.2 s] at l
  rw [← Weak.Cone.step_step _ k (one b), Weak.Cone.val_step _ q r] at l
  obtain ⟨G, new, rfl⟩ := add_right_comm b o u ▸ fractionRow_div out n m
  rw [show ((R.twist cv).nearCone J).act b (b + u) w = R.act (b + o) (b + u + o) fun _ => w from congrArg (fun s => R.act _ _ fun _ => s) (move_central J w.2)] at l
  exact (smul_mul_app_mulVec_act (Joins.twist (Poles.joins n q) cv) ..).symm.trans (mem_zeros.1 l G new)

theorem generic_mono : F.generic p T π cv J 1 ≤ F.generic p T π cv J z := fun _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Submodule.comap_mono fun v l => mem_zeros.2 fun G m => by
  have := mem_zeros.1 l G m
  rw [one_smul] at this; rw [Matrix.smul_mul, smul_eq_diagonal_mul, ← mulVec_mulVec, this, mulVec_zero]

include out far in
theorem generic_smul (l : Lies (B.rows ∪ T) z) {g : 𝔖} (fix : ∀ t ∈ B.rows ∪ T, g t = t) (q : Cvx a.1) {v} (m : v ∈ Weak.Cone.rowOf (F.generic p T π cv J z) q) :
    g⁻¹ • v ∈ Weak.Cone.rowOf (F.generic p T π cv J z) q := by
  obtain ⟨v, m, rfl⟩ := m
  have rows t (n : t ∈ B.rows) := fix t (.inl n)
  have turn {α β : Type} [Fintype β] (M : Matrix α β (Op A.L)) w : g • (M *ᵥ g⁻¹ • w) = (g • M) *ᵥ w := funext fun _ => by simp [mulVec, dotProduct, smul_sum]
  let C := (R.twist cv).nearCone J
  have one : C.act a a 1 = R.act (a + o) (a + o) 1 := congrArg (fun s => R.act _ _ fun _ => s) (moveHom J).map_one
  obtain ⟨w, val⟩ := (C.range_val q).ge ⟨g⁻¹ • C.val q v, eq_inv_smul_iff.2 ((turn ..).trans ((congrArg (· *ᵥ C.val q v)
    (by rw [one]; exact (lies_scalar 1 (.one (Weak.Cone.up cv q))).fixed rows)).trans ((C.val_step q q (Y.all.one_mem_sub a) v).symm.trans (Weak.Cone.val_eq ..))))⟩
  refine ⟨w, (mem_generic out far q).2 (mem_zeros.2 fun G ⟨i, N, f, off, e⟩ => (congrArg _ val).trans ?_), val⟩
  rw [← smul_eq_zero_iff_eq g, turn, copy_mul, (show Lies B.rows (π.app (a + o)) from lies_pi.2 fun i => lies_pi.2 (π.isLocal i · (Weak.Cone.up cv q) |>.2)).fixed rows,
    show g • z • G = z • g • G from Matrix.ext fun x y => (smul_mul' g z (G x y)).trans (congrArg (· * g • G x y) (l.fixed fix))]
  exact mem_zeros.1 ((mem_generic out far q).1 m) _ ⟨i, _, f.smul rows (F.isConvex i), (off.image g).mono (Set.image_subset_iff.2 fun t n k => n (g.injective (fix _ (.inr k)) ▸ k)),
    by rw [← e, copy_mul, (F.lies_row i).fixed rows]⟩

include out in
theorem zeros_iff (keeps : ∀ x ∈ F.ops p, Lies Tᶜ x → ∃ y, z * x = y * z) (i) {v} : v ∈ F.zeros p T π z (deg i) ↔ (z • F.row i * π.app (deg i)) *ᵥ v = 0 := by
  have j : Joins (deg i) (deg i) (1 : ℕ × ℕ × ℕ → Y.Ring) := .one (F.isConvex i)
  have one : Q.act _ _ 1 * π.app (deg i) = π.app _ := (π.comm j).symm.trans (π.one j.1)
  refine mem_zeros.trans ⟨fun k => ?_, ?_⟩
  · have x := Poles.joins p.one j.1
    simpa only [Matrix.smul_mul, Matrix.mul_assoc, one] using k _ ⟨i, Q.act _ _ 1, ⟨act_mem j, by rw [Q.mul j j, mul_one], 0, 1, _, p.one, x.mul j, Q.mul j x⟩, (lies_scalar 1 j).mono out, rfl⟩
  rintro k _ ⟨l, M, f, off, rfl⟩
  obtain ⟨y, e⟩ := keeps _ (.inr ⟨l, i, M, f, rfl⟩) (((lies_mul (lies_mul ((F.lies_row l).mono out) off) ((F.lies_col i).mono out)).apply ()).apply ())
  rw [← one, ← F.col_row, Matrix.mul_assoc (F.col i), ← Matrix.mul_assoc, Matrix.smul_mul,
    show z • (F.row l * M * F.col i) = diagonal (fun _ => y) * diagonal fun _ => z by ext : 1; simpa using e, Matrix.mul_assoc, ← smul_eq_diagonal_mul _ z, ← Matrix.smul_mul,
    ← mulVec_mulVec]
  exact (congrArg _ k).trans (mulVec_zero _)

end Folding

end FormsAsCovers.Summit.Prime.Inner
