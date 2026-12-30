import Gln.GaussianModel.QuaternionForms.Disc.Equation.Cokernel

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open scoped ENNReal PowerSeries Pointwise

variable {F D ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Fintype ι] {S : Scaling F D} {A P Q β : Profile D}
  {K : RIdeal (𝒪 F)⟦X⟧} {q : Const F} {a b : Pair F} {γ : Type*} [MulAction 𝔖 γ]

namespace Equations

theorem exists_square {b} (H : ConstBlock K q b) (χ : ι → (𝒪 F)⟦X⟧) :
    ∃ x : ι → Const F, ∀ j, ∃ r, χ j - (∑ i, χ i * C (𝒪.ofConst F (x i))) * C (𝒪.ofConst F q * r) ∈ K := by
  obtain ⟨x, m, d⟩ := exists_row_family .univ fun i => (H.rem (χ i) () : F)
  lift x to ι → Const F using m
  set a := ∑ i, H.rem (χ i) () * 𝒪.ofConst F (x i) with ha
  have qa : 𝒪.ofConst F q * a = a := by simp only [ha, Finset.mul_sum, ← mul_assoc, H.idem_rem _ ()]
  obtain ⟨γ, -, -, R⟩ := exists_isRow_apart (z := ()) (a := 1 - (q : F)) (b := a) (by simp) (by simp)
  refine ⟨fun i => x i * γ, fun j => ?_⟩
  obtain ⟨r, e⟩ : 1 - 𝒪.ofConst F q + a * 𝒪.ofConst F γ ∣ H.rem (χ j) () :=
    𝒪.coe_divides.1 (R.right.trans (by rw [ha, ← 𝒪.incl_apply, map_sum]; exact d j (by simp)))
  have := H.idem_rem (χ j) ()
  rw [e, ← mul_assoc] at this
  simp only [mul_add, mul_sub, ← mul_assoc, H.idem (), qa, mul_one, sub_self, zero_add, add_mul, right_eq_add, sub_mul, one_mul, sub_eq_zero] at this
  refine ⟨r, H.rem_eq_zero.1 (funext fun () => ?_)⟩
  rw [map_sub, Pi.sub_apply, H.rem_mul, map_sum, Finset.sum_apply, e]
  simp only [H.rem_mul]
  simp [add_mul, sub_mul, ← this, ha, Finset.sum_mul, mul_assoc]

theorem colattice_smul (h : Colattice K) (g : 𝔖) : Colattice (g • K) := let ⟨_, _, _, H⟩ := h; ⟨_, _, _, H.smul (by simp) g⟩

variable [VComplete F] (Δ : Disc S)

theorem exists_op (A : Profile D) (n : β ≠ 0) (small : β.mass ≤ 1) : ∃ (q : Const F) (b φ : (Const F)⟦X⟧) (n : ℕ) (ψ : Fin n → (Const F)⟦X⟧)
    (d : Fin n → 𝒪 F) (H : ConstBlock (Δ.K β) q b) (f : Pair F), q ⫫ f ∧ ‖q‖ = β.mass ∧ ConfigurationRing.base F _ q * f = jetOp H φ ψ d () ∧
      jetVector φ ψ d ∈ Δ.K A ∧ (∀ l, Δ.residue.red (d l) = 0) ∧ ∀ w ∈ Δ.K A, ∃ r, atOrigin Δ.residue w - (𝒪.ofConst F).series φ * C r ∈ Δ.K β := by
  obtain ⟨e, b, H, -, re⟩ := exists_block Δ.1 small
  have ie : e * e = e := Const.ext (congrArg 𝒪.val (H.idem ()))
  obtain ⟨g, eg, -⟩ := (Δ.isKernel A).exists_img
  obtain ⟨N, d⟩ := Δ.exists_X_pow_mem_origin (c := .id _) A
  rw [PreDisc.ker, ← eg, RIdeal.push_img, mem_img] at d
  obtain ⟨t, d : _ = Δ.residue.red.series g * t⟩ := d.mul_right b
  obtain ⟨t, sq⟩ : ∃ t, ∀ z, ∃ r, atOrigin Δ.residue g * z - atOrigin Δ.residue g * (𝒪.ofConst F).series (t * C e) * C r ∈ Δ.K β := by
    let χ (m : Option (Fin N)) := m.elim t (X ^ ·.1)
    obtain ⟨x, k⟩ := exists_square H fun m => atOrigin Δ.residue g * (𝒪.ofConst F).series (χ m)
    replace k (m) : ∃ r, atOrigin Δ.residue g * (𝒪.ofConst F).series (χ m) -
        atOrigin Δ.residue g * (𝒪.ofConst F).series ((∑ m, χ m * C (x m)) * C e) * C r ∈ Δ.K β := by
      simpa only [map_mul, map_sum, NHom.series_C₁, mul_assoc, ← Finset.mul_sum] using k m
    exact ⟨_, span_of_powers (n := N) H (fun z => ⟨_, _, Series.tail_zero z ▸ Series.tail_eq 0 z⟩) (PowerSeries.commute_X _)
      (fun m l => (k (some ⟨m, l⟩)).imp fun _ k => by rwa [show (𝒪.ofConst F).series (χ (some ⟨m, l⟩)) = X ^ m by simp [χ]] at k) Series.X_mem_stab
      ((k none).imp fun _ k => by
        rwa [show X ^ N * (𝒪.ofConst F).series b = atOrigin Δ.residue g * (𝒪.ofConst F).series (χ none) by
          simpa [χ, atOrigin] using congrArg (𝒪.ofConst F).series d])⟩
  obtain ⟨M, ψ, d, m, o⟩ := exists_vector Δ.residue (Δ.isKernel A).colattice (eg ▸ mul_mem_img g ((𝒪.ofConst F).series t))
  generalize hφ : Δ.residue.red.series (g * (𝒪.ofConst F).series t) = φ at m
  obtain ⟨f, q, u, w, p, iq, rq, uw, wu, ef⟩ := exists_rescale (ConfigurationRing.base F _) (a := jetOp H φ ψ d () * ConfigurationRing.base F _ e) ie
    (norm_pos_iff.1 (by simpa [re])) (by rw [← mul_assoc, base_mul_jetOp H ()]) (by rw [mul_assoc, ← map_mul, ie])
  have be (r) : (𝒪.ofConst F).series (b * C w) * C (𝒪.ofConst F u * r) = (𝒪.ofConst F).series b * C r := by
    conv_rhs => rw [← H.mul (), ← wu]
    simp [mul_assoc]
  have sp (z) : z - ∑ _ : Unit, (𝒪.ofConst F).series (b * C w) * C (𝒪.ofConst F u * H.rem z ()) ∈ Δ.K β := by simpa only [be] using H.sub_rem z
  have G : ConstBlock (Δ.K β) q (b * C w) := ⟨fun _ => by rw [← map_mul, iq], fun _ => by rw [← uw, map_mul _ u, be]; simp, fun z => ⟨_, sp z⟩, fun r m _ => by
    have := block_free H (r := 𝒪.ofConst F w * r ()) (by simpa [mul_assoc] using m)
    rw [← iq, ← uw, mul_assoc, ← mul_assoc w, wu]; simp [mul_assoc, this]⟩
  have rem (z) : G.rem z () = 𝒪.ofConst F u * H.rem z () := by
    rw [G.rem_eq (sp z), ← mul_assoc, ← map_mul, ← uw, mul_assoc u, wu, map_mul, mul_assoc, H.idem_rem _ ()]
  refine ⟨q, _, φ * C (e * w), M, ψ, fun l => d l * 𝒪.ofConst F (e * w), G, f, p, rq.trans re, ?_, ?_, by simp [o], fun z k => ?_⟩
  · rw [ef, jetOp, jetOp, map_mul _ φ, NHom.series_C₁, G.rem_mul]
    simp only [rem]
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  · simpa [jetVector, sub_mul, Finset.sum_mul, mul_assoc] using RIdeal.mul_mem m (C (𝒪.ofConst F (e * w)))
  · obtain ⟨z, rfl⟩ := mem_img.1 (eg ▸ k)
    obtain ⟨r, k⟩ := sq (atOrigin Δ.residue z)
    rw [← ie] at k; nth_rw 2 [← wu] at k
    exact ⟨𝒪.ofConst F u * r, by simpa [← hφ, mul_assoc, atOrigin] using k⟩

structure Good (P Q M : Profile D) (f : Pair F) : Prop where
  fresh : f ⫫ Δ.frames 0
  raises (B) : Δ.pair f • Δ.K B ≤ Δ.K (B + P)
  spans : Δ.K Q ≤ img (Δ.pair f)
  colattice : Colattice (img (Δ.pair f))
  len_eq (a : Pair F) : a ⫫ Δ.frames → a ⫫ f →
    SLen ⊤ (img (Δ.pair f) ⊔ img (Δ.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂M.measure

section
variable {Δ} {M : Profile D} {f : Pair F}

theorem Good.isEqn (h : Good Δ P Q M f) : Δ.IsEqn P Q f :=
  ⟨(vanishes_iff₀ h.fresh).2 (by simpa using RIdeal.smul_le.1 (h.raises 0) 1), (spans_iff₀ h.fresh).2 h.spans⟩

theorem Good.smul (h : Good Δ P Q M f) {g : 𝔖} (e : g • Δ.frames 0 = Δ.frames 0) : Good Δ P Q M (g • f) := by
  refine ⟨e ▸ h.fresh.smul g, fun B => RIdeal.smul_le.2 fun u m => ?_, ?_, by simpa [pair_smul _ e] using colattice_smul h.colattice g, fun a p q => ?_⟩
  · rw [← smul_K Δ.1 e, RIdeal.mem_copy] at m ⊢
    simpa [pair_smul _ e] using RIdeal.smul_le.1 (h.raises B) _ m
  · simpa only [smul_K Δ.1 e, RIdeal.copy_img, pair_smul _ e] using (RIdeal.copy_le_copy (g := g)).2 h.spans
  obtain ⟨k, fix, p⟩ := (show g⁻¹ • a ⫫ (f, Δ.frames 0) by
    rw [← smul_apart_smul (g := g)]; simpa [e, q] using Δ.apart_frames p 0).exists_away Δ.frames
  simp only [Prod.smul_mk, Prod.mk.injEq] at fix
  have := h.len_eq _ p (by simpa [fix.1] using (q.smul g⁻¹).smul k)
  rw [← fix.1, pair_smul _ fix.2, pair_smul _ fix.2, gauge_copy, ← gauge_copy _ g, ← pair_smul _ e, ← pair_smul _ e] at this
  simpa using this

end

theorem eventually_good (h : P ⋐ A) (k : A ⋐ Q) : ∀ᶠ β in Profile.thin (1 : D), ∃ (q : Const F) (b φ : (Const F)⟦X⟧) (n : ℕ)
    (ψ : Fin n → (Const F)⟦X⟧) (d : Fin n → 𝒪 F) (H : ConstBlock (Δ.K β) q b) (f : Pair F), (∃ g : 𝔖, Good Δ P Q (β.mass⁻¹ • β.adj.conv A) (g • f)) ∧
      q ⫫ f ∧ ‖q‖ = β.mass ∧ ConfigurationRing.base F _ q * f = jetOp H φ ψ d () ∧ jetVector φ ψ d ∈ Δ.K A ∧ (∀ l, Δ.residue.red (d l) = 0) ∧
        ∀ w ∈ Δ.K A, ∃ r, atOrigin Δ.residue w - (𝒪.ofConst F).series φ * C r ∈ Δ.K β := by
  have small := (Profile.tendsto_mass_thin (1 : D)).eventually (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  filter_upwards [Profile.thin_ne_zero 1, small, h.thin_left, Profile.tendsto_adj_thin_one.eventually (small.and k.thin_left)] with β n s fit ⟨s', fit'⟩
  obtain ⟨q, b, φ, N, ψ, d, H, f, all⟩ := exists_op Δ A n s
  refine ⟨q, b, φ, N, ψ, d, H, f, ?_, all⟩
  obtain ⟨p, r, e, m, o, sq⟩ := all
  obtain ⟨g, fix, l⟩ := exists_lies_zero Δ.1 ((q, b), jetVector φ ψ d, f)
  obtain ⟨l, l'⟩ := lies_prod.1 l
  have J : IsJet (Δ.K β) (fun _ : Unit => b) (jetVector φ ψ d) fun _ => f := by
    have j := congrArg (ConfigurationRing.var F (0 : Fin 2)).hom.series (H.mul ())
    simp only [map_mul, NHom.series_series, Point.hom_comp, NHom.series_C₁, Point.const] at j
    simpa [IsJet, ← e, ← mul_assoc, j] using isJet_jetOp (φ := φ) (ψ := ψ) (d := d) H
  have R : Rescaled Δ β A (g • q) (g • b) (g • φ) (g • jetVector φ ψ d) (g • f) :=
    ⟨fix β ▸ basis_smul H g, l, (lies_prod.1 l').1, (lies_prod.1 l').2, p.smul g, norm_pos_iff.1 (by simpa [r]), fix A ▸ RIdeal.smul_mem_copy.2 m,
      by rw [map_smul]; simp [jetVector, o], fun w m => let ⟨r, m⟩ := sq _ (RIdeal.mem_copy.1 ((fix A).ge m))
        ⟨g • r, (fix β).le (RIdeal.mem_copy.2 (by simpa [smul_sub] using m))⟩, J.smul (fix β)⟩
  exact ⟨Δ.perm 1 * g, mul_smul _ g f ▸ ⟨R.fresh, R.raises fit.fits, R.spans fit'.fits, R.colattice, fun _ k _ => R.len_eq (by simpa) s' k⟩⟩

theorem exists_good [Nominal γ] (h : P ⋐ Q) (z : γ) : ∃ M f, f ⫫ z ∧ Good Δ P Q M f := by
  obtain ⟨A, h, k⟩ := h.exists_between
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, G⟩, -⟩ := (eventually_good Δ h k).exists
  obtain ⟨g, e, p⟩ := G.fresh.exists_away z
  exact ⟨_, _, p, G.smul e⟩

end Equations

open Equations PreDisc

namespace Disc

variable [VComplete F] (Δ : Disc S)

theorem eventually_eqn_jetOp (h : P ⋐ A) (k : A ⋐ Q) : ∀ᶠ β in Profile.thin (1 : D), ∃ (q : Const F) (b φ : (Const F)⟦X⟧) (n : ℕ)
    (ψ : Fin n → (Const F)⟦X⟧) (d : Fin n → 𝒪 F) (H : IsConstBasis (Δ.K β) (fun _ : Unit => q) fun _ => b) (f : Pair F),
      Δ.IsEqn P Q f ∧ q ⫫ f ∧ ‖q‖ = β.mass ∧ ConfigurationRing.base F _ q * f = jetOp H φ ψ d () ∧ jetVector φ ψ d ∈ Δ.K A ∧ (∀ l, Δ.residue.red (d l) = 0) ∧
        ∀ χ ∈ RIdeal.push Δ.residue.red.series (Δ.K A), H.rem ((𝒪.ofConst F).series φ) () ∣ H.rem ((𝒪.ofConst F).series χ) () := by
  filter_upwards [eventually_good Δ h k] with β ⟨q, b, φ, n, ψ, d, H, f, ⟨g, G⟩, p, r, e, m, o, sq⟩
  refine ⟨q, b, φ, n, ψ, d, H, f, isEqn_smul.1 G.isEqn, p, r, e, m, o, fun χ m => ?_⟩
  obtain ⟨u, e, -⟩ := (Δ.isKernel A).exists_img
  rw [← e, RIdeal.push_img, mem_img] at m
  obtain ⟨t, rfl⟩ := m
  obtain ⟨r, m⟩ := sq _ (e ▸ mul_mem_img u ((𝒪.ofConst F).series t))
  exact ⟨r, (congrFun (H.rem_congr (by simpa [atOrigin_apply] using m)) ()).trans (H.rem_mul ..)⟩

theorem eventually_eqn (h : P ⋐ A) (k : A ⋐ Q) : ∀ᶠ β in Profile.thin (1 : D), ∃ f, f ⫫ Δ.frames ∧ Δ.IsEqn P Q f ∧ ∀ a : Pair F, a ⫫ Δ.frames → a ⫫ f →
    SLen ⊤ (img (Δ.pair f) ⊔ img (Δ.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂(β.mass⁻¹ • β.adj.conv A).measure := by
  filter_upwards [eventually_good Δ h k] with β ⟨_, _, _, _, _, _, _, _, ⟨_, G⟩, _⟩
  obtain ⟨g, e, p⟩ := G.fresh.exists_away Δ.frames
  exact ⟨_, p, (G.smul e).isEqn, (G.smul e).len_eq⟩

theorem exists_eqn [Nominal γ] (h : P ⋐ Q) (z : γ) : ∃ f, f ⫫ z ∧ Δ.IsEqn P Q f := let ⟨_, f, p, G⟩ := exists_good Δ h z; ⟨f, p, G.isEqn⟩

theorem _root_.QuaternionForms.Equations.colattice_of_spans (h : Δ.Spans P a) (k : a ⫫ Δ.frames) : Colattice (img (Δ.pair a)) := by
  obtain ⟨Q, i⟩ := P.exists_inside
  obtain ⟨_, f, p, G⟩ := exists_good Δ i a
  rw [spans_iff k] at h
  obtain ⟨u, e⟩ := mem_img.1 (h ((vanishes_iff₀ G.fresh).1 G.isEqn.1))
  have c := p.comm.map Δ.pair
  have e' : Δ.pair f = u * Δ.pair a := cancel_left (isUnit_constantCoeff Δ.1 (le_sup_of_le_left h)) (by rw [← mul_assoc, ← e, c.eq])
  convert G.colattice.colon u
  refine le_antisymm (by simp [e']) fun w m => mem_img.2 (Exists.imp (fun z m => ?_) (mem_img.1 (RIdeal.mem_colon.1 m)))
  exact cancel_left (isUnit_constantCoeff Δ.1 (le_sup_of_le_left G.spans)) (by rw [c.left_comm, ← m, ← mul_assoc, ← e])

theorem exists_division (h : Δ.Spans P a) (k : a ⫫ Δ.frames) : ∃ (m : ℕ) (p : Fin m → Const F) (b : Fin m → (Const F)⟦X⟧),
    Division (Δ.pair a) (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by
  obtain ⟨f, m, p, b, e, -, H, -⟩ := (colattice_of_spans Δ h k).exists_division
  exact ⟨m, p, b, (e ▸ H).division_at (.id _) (by simp)⟩

theorem smul_le_K (h : Δ.Vanishes P a) (k : a ⫫ Δ.frames) (A) : Δ.pair a • Δ.K A ≤ Δ.K (A + P) := by
  rw [← Δ.ker_id (P := A + P)]
  refine Δ.le_ker (by simp [Point.depth]) fun ε pos => ?_
  obtain ⟨B, i, l⟩ := A.exists_mass_inside (sub_lt_self _ pos)
  obtain ⟨_, f, p, G⟩ := exists_good Δ i a
  refine ⟨B + P, by rw [Profile.mass_sub, sup_eq_left.2 (by gcongr; exact i.le)]; simp; linarith, RIdeal.smul_le.2 fun u m => ?_⟩
  obtain ⟨u, rfl⟩ := mem_img.1 (G.spans m)
  rw [ker_id, ← (p.comm.map Δ.pair).left_comm, add_comm]
  exact RIdeal.smul_le.1 (G.raises P) _ (RIdeal.mul_mem ((vanishes_iff k).1 h) _)

theorem K_le_smul (h : Δ.Spans P a) (k : a ⫫ Δ.frames) (A) : Δ.K (A + P) ≤ Δ.pair a • Δ.K A := by
  have closed : SRk.Closed (Δ.pair a • Δ.K A) := by
    obtain ⟨_, _, _, H⟩ := Δ.exists_division h k
    obtain ⟨u, _, _, _, e, -, G⟩ := (Δ.isKernel A).colattice.exists_division
    rw [← e, smul_img]; exact closed_of_basis (H.times G).1
  have rk (P) : SRk ⊤ (Δ.K P) = .ofReal P.mass := by simpa using Δ.rk_ker (P := 0) (Q := P) (x := .id F) (by simp [Point.depth])
  refine closed (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_))
  obtain ⟨B, i, l⟩ := A.exists_mass_outside (lt_add_of_pos_right _ (NNReal.coe_pos.2 pos))
  obtain ⟨_, f, p, G⟩ := exists_good Δ i a
  have le : Δ.pair f • Δ.K P ≤ Δ.pair a • Δ.K A := RIdeal.smul_le.2 fun u m => by
    obtain ⟨u, rfl⟩ := mem_img.1 ((spans_iff k).1 h m)
    rw [(p.comm.map Δ.pair).left_comm]
    exact RIdeal.mul_mem_smul _ (RIdeal.mul_mem ((vanishes_iff₀ G.fresh).1 G.isEqn.1) _)
  refine (SRk.anti_right le).trans (ENNReal.le_of_add_le_add_left (a := SRk ⊤ (Δ.K (A + P))) (by simp [rk]) ?_)
  rw [SRk.add_of_le le_top (add_comm P A ▸ G.raises P)]
  refine (SRk.triangle _ (Δ.pair f • img 1) _).trans ((add_le_add (SRk.anti_right (Y' := Δ.K B) ?_) (SRk.smul_le ..)).trans ?_)
  · rw [smul_img, mul_one]; exact G.spans
  rw [img_one, rk, rk, rk, zero_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by simp) (by simp), ← ENNReal.ofReal_add (Profile.mass_nonneg _) ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by simp; linarith)

theorem vanishes_mul (h : Δ.Vanishes P a) (k : Δ.Vanishes Q b) : Δ.Vanishes (P + Q) (a * b) := by
  obtain ⟨g, p⟩ := exists_apart_copy (a, b) Δ.frames
  obtain ⟨p, q⟩ := prod_apart.1 p
  rw [← vanishes_smul (g := g), smul_mul', vanishes_iff (mul_apart p q), map_mul, add_comm]
  exact RIdeal.smul_le.1 (Δ.smul_le_K (vanishes_smul.2 h) p Q) _ (k g q)

theorem spans_mul (h : Δ.Spans P a) (k : Δ.Spans Q b) : Δ.Spans (P + Q) (a * b) := by
  obtain ⟨g, p⟩ := exists_apart_copy (a, b) Δ.frames
  obtain ⟨p, q⟩ := prod_apart.1 p
  rw [← spans_smul (g := g), smul_mul', spans_iff (mul_apart p q), map_mul, add_comm, ← smul_img]
  exact (Δ.K_le_smul (spans_smul.2 h) p Q).trans (Submodule.map_mono (k g q))

end Disc
end QuaternionForms
