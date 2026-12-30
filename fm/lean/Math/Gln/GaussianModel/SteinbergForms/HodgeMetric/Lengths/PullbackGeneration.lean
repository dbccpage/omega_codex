import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.UltrapowerAction
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.NoCommonZero
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RingStructure
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Main

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg)
open Frac (of S)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {D E : Filling.Divisor n} {𝒰 : Ultrafilter ℕ}
  [Unbounded (𝒰 : Filter ℕ)] {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var}
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {L L' : 𝒜.Line} {f q : Frac Y 𝒰} {Ψ : Width} {α : Type*} [MulAction Laurent.Sym α] {w : α}

omit [n.AtLeastTwo] in
theorem exists_inverse (z : deg D = deg E) : ∃ a ∈ S Y 𝒰 (D - E), ∃ b ∈ S Y 𝒰 (E - D), a * b = 1 := by
  obtain ⟨a, b, k, -⟩ := Y.exists_unit (D := D - E) (by simp [z]) Set.countable_empty
  refine ⟨_, Frac.exact_le ⟨fun _ => ⟨a, _, k.left.mem⟩, fun _ => k.left.mem, rfl⟩, _,
    Frac.exact_le ⟨fun _ => ⟨b, _, k.right.mem⟩, fun _ => by simpa using k.right.mem, rfl⟩, ?_⟩
  rw [← map_mul, Frac.of_congr (b := 1) (.of_forall fun _ => k.mul), _root_.map_one]

variable (p : Probe Y 𝒰) (φ : Mapped T v) (h : v.IsForms 𝒰 𝒜)

def products (L : 𝒜.Line) (D : Filling.Divisor n) := ⨆ t : {t // t ∈ φ.Hom 1 L ∧ t ⫫ p.z}, (p.act t).image (p.frame D)

variable {p φ} in
theorem le_products (m : f ∈ φ.Hom 1 L) (a : f ⫫ p.z := by fresh_sites) : (p.act f).image (p.frame D) ≤ products p φ L D := le_iSup_of_le ⟨f, m, a⟩ le_rfl

theorem image_products {X} (k : ∀ t ∈ φ.Hom 1 L, t ⫫ p.z → (p.act (f * t)).image (p.frame D) ≤ X) (a : f ⫫ p.z := by fresh_sites) :
    (p.act f).image (products p φ L D) ≤ X :=
  Lin.Map.image_le_iff.2 (iSup_le fun ⟨t, m, b⟩ => Lin.Map.image_le_iff.1 (p.image_mul f t _ a b ▸ k t m b))

include h in
theorem image_hom (m : f ∈ φ.Hom L L') (a : f ⫫ p.z := by fresh_sites) : (p.act f).image (products p φ L D) ≤ products p φ L' D :=
  image_products p φ fun _ k _ => le_products ((φ.data h).comp m k)

variable [V.Generating] (erg : T.Ergodic) (Φ : Width →L[ℝ] Width)

structure Pulls : Prop where
  mono : Monotone Φ
  triv (N : 𝒜.Line) : 𝒜.IsLine N → ((φ.data h).width N).Pos → ∃ q, (φ.host h erg).Triv N (Φ ((φ.data h).width N)) q

namespace Pulls

variable {φ h erg Φ} (pull : Pulls φ h erg Φ)
include pull

theorem nonneg (l : 0 ≤ Ψ) : 0 ≤ Φ Ψ := by simpa using pull.mono l

theorem exists_triv (l : 𝒜.IsLine L) (e : (φ.data h).width L = Ψ) (pos : Ψ.Pos) (a : L ⫫ w) : ∃ q, (φ.host h erg).Triv L (Φ Ψ) q ∧ q ⫫ w := by
  subst e
  obtain ⟨q, t⟩ := pull.triv L l pos
  obtain ⟨g, fix, a⟩ := a.exists_copy q
  exact ⟨_, by have := t.smul g; rwa [fix] at this, a⟩

theorem flag_le (l : 𝒜.IsLine L) (e : (φ.data h).width L = Ψ) (pos : Ψ.Pos) (t : (φ.host h erg).Triv L (Φ Ψ) q) (a : L ⫫ p.z) (d : q ⫫ p.z) {x y : Wall n}
    (flag : IsFlag x y) : p.frame (D + poles n (Φ Ψ) - (.single x (Φ Ψ 0) + .single y (Φ Ψ 1))) ≤ (p.act q).image (products p φ L D) := by
  obtain ⟨b, ⟨sx, cx, ex⟩, sy, cy, ey⟩ := flag
  let g (_ : ℕ) : Γ × SL(n, ℚ_[ℓ]) := (1, b)
  have k := (h.translate.choose_spec.2.2 fun i => (φ.act (g⁻¹ i))⁻¹).1 L
  obtain ⟨r, t', c⟩ := pull.exists_triv (L := φ.line h g⁻¹ L) (k.1 l) (e ▸ funext fun _ => congrFun k.2.1 _) pos (a.of fun s e => (k.2.2.2 s).symm.trans (congrArg _ e))
  replace c : Frac.move T g r ⫫ p.z := c.of fun s e => by rw [← Frac.move_smul, e]
  have u := t'.unit.map (Frac.move T g)
  have mult {s} (m : s ∈ φ.Hom 1 L) : Frac.move T g r * s ∈ S Y 𝒰 (.single x (Φ Ψ 0) + .single y (Φ Ψ 1)) := by
    convert Frac.move_S T (g := g) (t'.mult _ (by simpa using φ.move_hom h g⁻¹ m)) fun _ =>
      ⟨Φ Ψ 0 * (cx.valuation * T.size x.side) + Φ Ψ 1 * (cy.valuation * T.size y.side), ?_⟩ using 1
    · simp [← Frac.mul_move]
    filter_upwards [T.ord_smul sx ex, T.ord_smul sy ey] with z a b
    simp [Divisor.poles_apply, Finsupp.mapDomain_add, Filling.Forms.weight, g, a, b]; linarith
  have degree : Divisor.deg (.single x (Φ Ψ 0) + .single y (Φ Ψ 1)) = deg (poles n (Φ Ψ)) := by simp [← sx, ← sy, funext_iff, Fin.forall_fin_two]
  generalize (Finsupp.single x (Φ Ψ 0) + _ : Filling.Divisor n) = E at *
  have form : Frac.move T g r * q⁻¹ ∈ S Y 𝒰 (E - poles n (Φ Ψ)) := by
    obtain ⟨i, mi, j, mj, one⟩ := exists_inverse (Y := Y) (𝒰 := 𝒰) degree
    have := t.dvd (Θ := Φ Ψ) (p := j * Frac.move T g r) fun s m => by rw [mul_assoc]; exact Frac.mul_S mj (mult m)
    simpa [← mul_assoc, one] using Frac.mul_S mi this rfl
  have sec : (p.act (Frac.move T g r)⁻¹).image (p.frame D) ≤ products p φ L D := p.image_le_of_span fun ε pos => by
    obtain ⟨s, m, k, large⟩ := t'.gen ε pos
    obtain ⟨i, mi, ui⟩ := Frac.exists_unit_exact (Y := Y) (𝒰 := 𝒰) (D := poles n (both ε) - (poles n (both ε)).mapDomain (b • ·)) (by simp)
    have back {s} (m : s ∈ S Y 𝒰 (poles n (both ε))) : Frac.move T g s * i ∈ S Y 𝒰 (poles n (both ε)) :=
      Frac.mul_S (Frac.move_S T (g := g) (E := (poles n (both ε)).mapDomain (b • ·)) m fun _ => ⟨0, by simp [g]⟩) (Frac.exact_le mi) (add_sub_cancel ..)
    refine ⟨_, inferInstance, L, φ.Hom 1 L, a, fun s m g fix a => le_products (by simpa [fix] using (φ.data h).smul_hom g m), _, back k,
      by rwa [Frac.norm_mul_unit _ ui, Frac.norm_move], ?_⟩
    rw [map_mul, mul_assoc, inv_mul_left u, Submodule.span_eq]
    refine Submodule.mul_induction_on m (fun x a y b => ?_) fun x y a b => by rw [map_add, add_mul]; exact add_mem a b
    rw [map_mul, mul_assoc]
    exact Submodule.mul_mem_mul (by simpa [← Mapped.mul_line] using φ.move_hom h g a) (back b)
  grw [← sec, ← p.image_le form (D + poles n (Φ Ψ) - E) D, ← p.image_mul (Frac.move T g r)⁻¹ (Frac.move T g r * q⁻¹), inv_mul_left u, ← p.image_mul q q⁻¹,
    mul_inv t.unit, p.act_one, Lin.Map.image_one]

theorem rk_le (ample : D.Ample) (pos : Ψ.Pos) : ∀ L, 𝒜.IsLine L → (φ.data h).width L = Ψ → L ⫫ p.z → rk (p.frame (D + poles n (Φ Ψ))) ≤ rk (products p φ L D) := by
  obtain ⟨N, wide⟩ := (eventually_all.2 fun k => ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * (n * Φ Ψ k))).eventually_le_const
    ((zero_mul _).trans_lt (ample k)))).exists
  obtain ⟨w, rfl⟩ : ∃ w, (N + 1 : ℝ) • w = Ψ := ⟨_, smul_inv_smul₀ (by positivity) Ψ⟩
  have small : Width.Pos w := fun k => pos_of_mul_pos_right (pos k) (by positivity)
  have z := pull.nonneg fun k => (small k).le
  replace wide k : 2 * (n * Φ w k) ≤ deg D k := (wide k).trans_eq' (by simp; field_simp)
  have base {L q Ψ} (l : 𝒜.IsLine L) (e : (φ.data h).width L = w) (t : (φ.host h erg).Triv L (Φ w) q) (a : L ⫫ p.z) (d : q ⫫ p.z) (nn : 0 ≤ Ψ) :
      p.frame (D + poles n Ψ + poles n (Φ w)) ≤ (p.act q).image (products p φ L (D + poles n Ψ)) := by
    have mono {D E} (l : D ≤ E) : p.frame D ≤ p.frame E := (udiag 𝒰 K).mono (probed_mono _ l)
    refine of_flags (p := (p.frame · ≤ _)) z (fun k => by simp; linarith [wide k, show 0 ≤ Ψ k from nn k, show 0 ≤ Φ w k from z k]) (fun _ _ l => (mono l).trans)
      (fun {E} b k wide le => le_trans ?_ (Finset.univ.sup_le fun i _ => le i)) (pull.flag_le p l e small t a d)
    simp only [Probe.frame, ulim_const_eq_ultrapowerDiagonal, ← Hom.map_finsetSup]
    refine (udiag 𝒰 K).mono ((probed_eq _ le_rfl).trans_le (Lin.Map.image_le_iff.2 ?_))
    refine ((T.graded b 0).frame_eq (k := k) (fun _ => rfl) (fun _ => z k) (by simpa)).trans_le (Finset.sup_le fun i m => ?_)
    exact Lin.Map.image_le_iff.1 (Finset.le_sup_of_le m (probed_eq _ (sub_le_self _ (Finsupp.single_nonneg.2 (z k)))).ge)
  clear pos
  induction N with
  | zero =>
    intro L l e a
    rw [Nat.cast_zero, zero_add, one_smul] at e ⊢
    obtain ⟨q, t, d⟩ := pull.exists_triv l e small a
    simpa using (rk_mono (base l e t a d le_rfl)).trans (Lin.Map.rk_image_le ..)
  | succ N ih =>
    have pos : Width.Pos ((N + 1 : ℝ) • w) := fun k => mul_pos (by positivity) (small k)
    rw [Nat.cast_succ, add_smul _ 1, one_smul]
    generalize (N + 1 : ℝ) • w = Ψ at *
    intro L l e a
    obtain ⟨M, lM, eM, aM⟩ := (φ.data h).exists_line w p.z
    obtain ⟨N, lN, eN, aN⟩ := (φ.data h).exists_line Ψ (M, p.z)
    obtain ⟨r, tM, dM⟩ := pull.exists_triv lM eM small aM
    obtain ⟨q, tN, dN⟩ := pull.exists_triv lN eN pos aN
    obtain ⟨_, aN⟩ := apart_prod.1 aN
    obtain ⟨_, _⟩ := apart_prod.1 dN
    have onto : (p.act q).image (products p φ N D) = p.frame (D + poles n (Φ Ψ)) :=
      eq_of_le_of_rk_le (image_products p φ fun s m _ => p.image_le (tN.mult s m) _ _) ((ih N lN eN aN).trans (p.rk_image tN.unit _).ge)
    have step : products p φ M (D + poles n (Φ Ψ)) ≤ (p.act q).image (products p φ (M * N) D) := iSup_le fun ⟨s, m, _⟩ => p.image_le_of_span fun ε pos => by
      obtain ⟨t, fresh, span⟩ := (φ.host h erg).exists_sections (z := (N, q, p.z)) lM (by rwa [← eM] at small) (by fresh_sites) pos
      obtain ⟨c, mc, u, span⟩ := span s m
      simp only [apart_prod] at fresh
      refine ⟨_, inferInstance, fun x : t => x.1, t, pi_apart.2 fun x => (fresh _ x.2).2.2.2, fun x m g fix _ => ?_, c, mc, by simp [norm_unit u, pos.le], span⟩
      rw [show g • x = x from congrFun fix ⟨x, m⟩]
      obtain ⟨m, _, _, _⟩ := fresh x m
      rw [← onto, ← p.image_mul x q, comm x q, p.image_mul q x]
      exact Lin.Map.image_mono _ (image_hom p φ h ((φ.data h).twist m lN))
    obtain ⟨θ, m, u, _⟩ := (φ.data h).exists_unit (L := M * N) (Rows.isLine_mul lM lN) l (by rw [Data.width_mul, eM, eN, e, add_comm]) p.z
    grw [map_add, map_add, ← add_assoc, base lM eM tM aM dM (pull.nonneg fun k => (pos k).le), Lin.Map.rk_image_le, step, Lin.Map.rk_image_le,
      ← p.rk_image u (products ..), image_hom p φ h m]

theorem exists_onto (ample : D.Ample) (pos : Ψ.Pos) (l : 𝒜.IsLine L) (e : (φ.data h).width L = Ψ) (a : L ⫫ p.z) :
    ∃ q, IsUnit q ∧ q ⫫ p.z ∧ (p.act q).image (products p φ L D) = p.frame (D + poles n (Φ Ψ)) :=
  have ⟨q, t, d⟩ := pull.exists_triv l e pos a
  ⟨q, t.unit, d, eq_of_le_of_rk_le (image_products p φ fun s m _ => p.image_le (t.mult s m) _ _) ((pull.rk_le p ample pos L l e a).trans (p.rk_image t.unit _).ge)⟩

end SteinbergForms.Cover.Lengths.Pulls
