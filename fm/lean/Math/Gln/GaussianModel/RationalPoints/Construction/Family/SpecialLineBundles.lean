import Gln.GaussianModel.RationalPoints.Construction.Family.Mixture
import Gln.GaussianModel.RationalPoints.Construction.Family.Slopes

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] {ι κ β β' J : Type} [Finite ι] [Finite κ] [Finite β] [Finite β'] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]
  {τ : Type*} [Fintype τ]

variable (k) in
structure Similar (N : L.Sub ι) (N' : L.Sub κ) : Prop where
  fwd : ∃ f : Matrix κ ι k, N.scalarMap₂ f = N'
  bwd : ∃ g : Matrix ι κ k, N'.scalarMap₂ g = N

namespace Similar
section
variable {N : L.Sub ι} {N' : L.Sub κ} (h : Similar k N N')
include h

omit [Ranked L] in
theorem symm : Similar k N' N := ⟨h.2, h.1⟩

omit [Ranked L] in
theorem mem {P : Class L} [P.HasScalars k] (m : P N) : P N' := h.1.elim fun _ e => e ▸ P.kmap m

theorem rk_eq : rk N = rk N' := le_antisymm (h.2.elim fun _ e => e ▸ rank_scalarMap_le ..) (h.1.elim fun _ e => e ▸ rank_scalarMap_le ..)

theorem exists_injective : ∃ f : Matrix κ ι k, N.scalarMap₂ f = N' ∧ N ⊓ scalarKer f = ⊥ :=
  h.1.imp fun f e => ⟨e, rk_eq_zero.1 (by linarith [e ▸ rk_kexact f N, h.rk_eq])⟩

theorem d_le [Ground k] [Uncountable k] {B : FibreDeg k L} (m : B.C N) : B.d N ≤ B.d N' :=
  let ⟨f, e, z⟩ := h.exists_injective; by simpa [e, z] using B.kfibre f m B.C.bot

end
variable [Ground k] [Uncountable k] {N : (Fam (J → M k) L).Sub ι} {N' : (Fam (J → M k) L).Sub κ} (h : Similar k N N') {B : FibreDeg k L} {T : Vectors J τ}
include h

theorem fibre : ∀ᶠ p in general _, Similar k (N.fibre p) (N'.fibre p) := by
  obtain ⟨⟨f, e⟩, g, e'⟩ := h
  filter_upwards [eventually_fibre_scalarMap_eq N f, eventually_fibre_scalarMap_eq N' g] with p a b using ⟨⟨f, by rw [← a, e]⟩, g, by rw [← b, e']⟩

theorem fibreDeg_eq (m : B.C.fam _ N) : B.deg N = B.deg N' := .symm <| FibreDeg.deg_eq <| by
  filter_upwards [h.fibre, m, B.fibre_deg m] with p h m e using e ▸ le_antisymm (h.symm.d_le (h.mem m)) (h.d_le m)

variable [Complete L] {t : J → ℤ}

private theorem deg_le (m : Fam.Fin t N) : Fam.deg t N ≤ Fam.deg t N' :=
  let ⟨f, e, z⟩ := h.exists_injective; by simpa [e, z] using deg_kfibre f m (Class.bot _)

theorem deg_eq (m : Fam.Fin t N) : Fam.deg t N = Fam.deg t N' := le_antisymm (h.deg_le m) (h.symm.deg_le (h.mem m))

omit [Fintype τ] in
theorem mem_mix (m : B.Mem T N) : B.Mem T N' :=
  ⟨h.mem m.1, h.1.elim fun f e => e ▸ scalarMap_le_iff_le_scalarComap.2 (m.2.trans (pow_le_scalarComap ..)), fun i => h.mem (m.3 i)⟩

theorem mix_eq (m : B.Mem T N) : (B.mix ι T).d N = (B.mix κ T).d N' := by simp [h.fibreDeg_eq m.1, h.deg_eq (m.3 _)]

end Similar

variable [Ground k] [Uncountable k] [Complete L] {t : J → ℤ} {w : β → M k → k} {w' : β' → M k → k} {Y Y' : (Fam (J → M k) L).Sub ι} {u : M k}

namespace Fam

@[simp] theorem shift_shift (v : M k) : shift t u (shift t v Y) = shift t (v + u) Y := by simp only [pull_pull, move_move]

@[simp] theorem shift_zero : shift t 0 Y = Y := eq_iff.2 ((fibre_pull ..).mono fun _ e => by rw [e, move_zero])

@[gcongr] theorem Γ_le_Γ (l : Y ≤ Y') : Γ t w Y ≤ Γ t w Y' := by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]

variable (k) in
abbrev stdBasis (a : ℕ) := secBasis (.single (0 : M k) a)

omit [Uncountable k] in
theorem isBasis_std (a : ℕ) : IsBasis (stdBasis k a) a := by simpa using isBasis_sec (.single (0 : M k) a)

variable (t Y) in
abbrev sec (a : ℕ) := Γ t (stdBasis k a) Y

omit [Ground k] [Uncountable k] [Finite β] in
private theorem exists_multiplies {g : M k → k} (h : ∀ b, g * w b ∈ Submodule.span k (.range w')) : ∃ f, Multiplies f g w w' := by
  have := Fintype.ofFinite β'
  choose f e using fun b => (Submodule.mem_span_range_iff_exists_fun k).1 (h b)
  exact ⟨.of fun b' b => f b b', fun b u => by simpa [finsum_eq_sum_of_fintype, mul_comm] using congrFun (e b) u⟩

private theorem exists_onto {a : ℕ} (h : IsBasis w a) (h' : IsBasis w' a) (pos : 0 < a) {g : M k → k} (n : ∀ u, g u ≠ 0)
    (e : Submodule.span k (.range w') = scaled g (.span k (.range w))) : ∃ f : Matrix _ _ k, (Γ t w Y).scalarMap₂ f = Γ t w' Y := by
  obtain ⟨f, m⟩ := exists_multiplies (w := w) (w' := w') (g := g) fun b => e ▸ mem_scaled.2 ⟨_, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
  have b (β : Type) [Finite β] : (⊥ : L.Sub ι).right β = ⊥ := by simp [← rk_eq_zero, rk_bot]
  have z := kcomap_Γ (t := t) (Y := const _ (⊥ : L.Sub ι)) m (.of_forall n)
  rw [Γ_const t h, Γ_const t h', b, b, Lax.map_bot, Lax.map_bot] at z
  refine ⟨kroneckerOneRight ι f, eq_of_le_of_rk_le (scalarMap_le_iff_le_scalarComap.2 (kcomap_Γ m (.of_forall n)).ge) ?_⟩
  rw [rk_scalarMap_eq_exc_scalarKer, scalarKer, z, excess_bot₂, rk_Γ t Y h pos, rk_Γ t Y h' pos]

variable (t Y) in
theorem exists_similar {a : ℕ} (h : IsBasis w a) (pos : 0 < a) : ∃ c, Similar k (shift t c (sec t Y a)) (Γ t w Y) := by
  have s := isBasis_std (k := k) a
  obtain ⟨c, m, n, e⟩ := s.system.exists_translate h.system (by omega)
  have sp : Submodule.span k (.range fun b u => stdBasis k a b (u + c)) = composed (· + c) (.span k (.range (stdBasis k a))) := by
    rw [composed, Submodule.map_span, ← Set.range_comp]; rfl
  have s' : IsBasis (fun b u => stdBasis k a b (u + c)) a := ⟨s.indep.map' (.funLeft k k (· + c))
    (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ (add_right_surjective c))), sp ▸ s.system.add c⟩
  have : shift t (-c) (sec t Y a) = Γ t (fun b u => stdBasis k a b (u + c)) Y := by
    refine eq_of_le_of_rk_le ((le_Γ_iff t Y s'.inSystem).2 fun u => ?_) (by rw [rk_Γ t Y s' pos, Emb.rk_eq]; rfl)
    have := (shift t (-c)).mono ((le_Γ_iff t Y s.inSystem).1 le_rfl (u + c))
    rwa [Hom.map_kcomap, shift_shift, add_neg_cancel_right] at this
  rw [← sp] at e
  exact ⟨-c, this ▸ ⟨exists_onto s' h pos n e, exists_onto h s' pos (g := m⁻¹) (by simpa) (by rw [e, scaled_inv_scaled n])⟩⟩

theorem _root_.GaussianFoundations.Points.Construction.IsBasis.exists_divide {a : ℕ} {S : Finset (M k)} (h : IsBasis w (a + S.card)) :
    ∃ (n : ℕ) (w' : Fin n → M k → k) (f : Matrix β (Fin n) k), IsBasis w' a ∧ Multiplies f (theta S) w' w ∧
      (∀ Y : (Fam (J → M k) L).Sub ι, (Γ t w Y).scalarComap (kroneckerOneRight ι f) = Γ t w' Y) ∧
        ∀ N : (Fam (J → M k) L).Sub (β × ι), Similar k (N.scalarComap (kroneckerOneRight ι f)) (N ⊓ Curve.cut w S fun _ => ⊥) := by
  obtain ⟨n, w', f, b, m, ⟨g, i⟩, e⟩ := h.exists_vanishing S
  refine ⟨n, w', f, by simpa using b, m, fun Y => kcomap_Γ m (by simp), fun N => ?_⟩
  rw [← e, inf_comm, ← scalarMap_scalarComap]
  have (x : Fin n × ι → (Fam (J → M k) L).M) : act (kroneckerOneRight ι g) (act (kroneckerOneRight ι f) x) = x := by simp [← act_scalarComp, i]
  exact ⟨⟨_, rfl⟩, kroneckerOneRight ι g, by ext; simp [this, -act_kroneckerOneRight]⟩

variable (t Y) in
theorem exists_similar_cut {a : ℕ} {S : Finset (M k)} (h : IsBasis w (a + S.card)) (pos : 0 < a) :
    ∃ c, Similar k (shift t c (sec t Y a)) (Γ t w Y ⊓ Curve.cut w S fun _ => ⊥) := by
  obtain ⟨n, w', f, b, -, e, s⟩ := h.exists_divide (t := t) (L := L) (ι := ι)
  obtain ⟨c, ⟨f₁, a₁⟩, g₁, b₁⟩ := exists_similar t Y b pos
  obtain ⟨⟨f₂, a₂⟩, g₂, b₂⟩ := e Y ▸ s (Γ t w Y)
  exact ⟨c, ⟨scalarComp f₂ f₁, by rw [scalarMap_scalarComp, a₁, a₂]⟩, scalarComp g₁ g₂, by rw [scalarMap_scalarComp, b₂, b₁]⟩

variable (t Y) in
theorem exists_similar_zero {a : ℕ} (h : IsBasis w (a + 1)) (pos : 0 < a) (u) : ∃ c, Similar k (shift t c (sec t Y a)) (Γ t w Y ⊓ scalarKer (evalAt ι w u)) := by
  simpa [Curve.cut] using exists_similar_cut t Y (S := {u}) h pos

end Fam

namespace FibreDeg
variable {B : FibreDeg k L} {T : Vectors J τ}

omit [Fintype τ] in
theorem Mem.shift (h : B.Mem T Y) (t : J → ℤ) (u : M k) : B.Mem T (shift t u Y) :=
  ⟨Class.fam_pull _ _ h.1, by simpa using (Fam.shift t u).mono h.2, by simpa using h.3⟩

omit [Fintype τ] in
@[simp] theorem mem_shift : B.Mem T (shift t u Y) ↔ B.Mem T Y := ⟨fun h => by simpa using h.shift t (-u), fun h => h.shift t u⟩

theorem mix_shift (h : B.Mem T Y) : (B.mix ι T).d (shift t u Y) = (B.mix ι T).d Y := by simp [deg_pull _ _ h.1]

end FibreDeg
end GaussianFoundations.Points.Construction
