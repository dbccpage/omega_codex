import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.TestFunction

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical
variable [Datum]

theorem exists_dual : ∃ c : ℕ, c ≠ 0 ∧ ∀ N (ξ : AlgebraAdeles), (∀ y, Divides N y → comp arch y = 0 → psi (trd (y * ξ)) = 1) → ∀ i, c * (N * Alg.coords ξ i) ∈ integral F := by
  choose d e using Alg.exists_repr_eq (B := D)
  obtain ⟨A, a, p⟩ := Automorphic.Tate.exists_conductor F
  obtain ⟨B, b, q⟩ := Automorphic.Tate.exists_denominator_compact (Set.finite_range fun i : _ × _ => Alg.coords (Alg.of (Adele F) (d i.1)) i.2).isCompact
  refine ⟨A * B, mul_ne_zero a b, fun N ξ h i => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine p _ fun u o => .trans (congrArg psi ?_) (h ((N * u * B) • Alg.of _ (d i)) (fun j v => ?_) ?_)
  · rw [smul_mul_assoc, map_smul, reducedTrace_mul_comm, ← e, Alg.coords_apply, smul_eq_mul]; ring
  · grw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, map_mul, norm_mul, mul_mem o.2 (q _ ⟨(i, j), rfl⟩) v, mul_one, map_natCast]
  · simp only [comp_smul, map_mul, norm_le_zero_iff.1 o.1, mul_zero, zero_mul, zero_smul]

structure Shares (f : Frame) (N : ℕ) (a : F) (χ : Class F →ₜ* Circle) : Prop where
  ne : N ≠ 0
  unit : IsUnit a
  le : ∀ v ∉ f.S, ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1
  direct : ∀ g ∈ core f, g.1 - 1 ∈ lattice f N → (pull χ (det g) : ℂ) = 1
  dual : ∀ g ∈ core f, Dual f N a g → (pull χ (det g) : ℂ) = 1
  regular {η} : Dual f N a η → ∀ v ∈ f.S, part v η ≠ 0

theorem exists_shares : ∃ C : ℕ, C ≠ 0 ∧ ∀ {f : Frame} {Q : ℕ} {χ χ'}, f.IsLarge → Q ≠ 0 → (∀ v ∈ f.S, ‖(Q : v.adicCompletion F)‖ < 1) →
    (∀ v ∉ f.S, (pnorm v).Coprime (C * Q)) → IsDeep (C * Q) χ → IsShallow Q χ' → ∃ N a, Q ∣ N ∧ Shares f N a χ' ∧ ∀ g ∈ core f, g.1 - 1 ∈ lattice f N →
      (∀ v, ‖ev v (det g).1‖ = 1) ∧ (pull χ (det g) : ℂ) = psi (trd (g.1 - 1) * withArch 0 (algebraMap F _ a)) := by
  obtain ⟨c, zc, taylor⟩ := exists_taylor
  obtain ⟨d, zd, dual⟩ := Sign.exists_dual
  refine ⟨2 * d * c * c, by positivity, fun {f Q χ χ'} big zQ small cop deep shallow => ?_⟩
  generalize eP : 2 * d * c * c * Q = P at cop deep
  have zP : P ≠ 0 := eP ▸ by positivity
  have QP : Q ∣ P := Dvd.intro_left _ eP
  have zN := mul_ne_zero zc zP
  have units {z : Idele F} (a : ∀ v ∉ f.S, ‖ev v z.1‖ = 1) (b : z.1 - 1 ∈ multiples F Q) (v) : ‖ev v z.1‖ = 1 :=
    (em (v ∈ f.S)).elim (fun s => norm_eq_one (by simpa only [map_sub, map_one] using (b v).trans_lt (small v s))) (a v)
  obtain ⟨a, ea⟩ : IsUnit (2 / P ^ 2 : F) := by simpa
  have unit (v) (s : v ∉ f.S) : ‖algebraMap F (v.adicCompletion F) a‖ = 1 := by
    rw [ea, map_div₀, map_pow, map_natCast, map_ofNat, norm_div, norm_pow, norm_nat_eq_one.2 (cop v s), one_pow, div_one]
    exact_mod_cast norm_nat_eq_one.2 ((cop v s).coprime_dvd_right (n := 2) ⟨d * c * c * Q, by rw [← eP]; ring⟩)
  have near {y} (l : y ∈ lattice f (c * P)) : Divides (c * P) y := fun i v => (em (v ∈ f.S)).elim (l.2 v · i) fun s =>
    ((big.whole v s y).1 (mem_order.1 l.1 v s) i).trans (norm_nat_eq_one.2 (((cop v s).coprime_dvd_right ⟨2 * d * c * Q, by rw [← eP]; ring⟩).mul_right (cop v s))).ge
  have far {ξ} (z : Dual f (c * P) a ξ) : reducedNorm₂ ((diag a⁻¹).1 • ξ) - 1 ∈ multiples F Q := by
    refine (taylor Q zQ _ fun i v => le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (dual (c * P) _ (fun y l => z y
      ⟨mem_order.2 fun v s => (big.whole v s y).2 fun i => integral_of_multiple (l i) v, fun v _ i => l i v⟩) i v))).1
    rw [← norm_mul]; refine (congrArg norm ?_).le
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, diag_val, ev_withArch, ev_algebraMap, Units.val_inv_eq_inv_val, ea, inv_div,
      map_div₀, map_pow, map_natCast, map_ofNat, ← eP]
    have : (Q : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 zQ
    push_cast; field_simp
  have one {g : AlgebraAdelesˣ} (l) := multiples_le QP (taylor P zP g (near l)).1
  refine ⟨c * P, a, QP.mul_left c, ⟨zN, a.isUnit, (unit · · |>.le), fun g o l => shallow (det g) (units (fun _ => norm_core o) (one l)) (one l), fun g o z => ?_, fun z v s e => ?_⟩,
    fun g o l => have u := units (z := det g) (fun _ => norm_core o) (one l); ⟨u, ea ▸ deep _ _ u (taylor P zP _ (near l)).1 (taylor P zP _ (near l)).2⟩⟩
  · have l : (diag a⁻¹ ^ n * det g).1 - 1 ∈ multiples F Q := by simpa only [reducedNorm_smul₂, Units.val_mul, Units.val_pow_eq_pow_val, val_unitNrd] using far z
    have := shallow _ (units (fun v s => by
      rw [Units.val_mul, map_mul, norm_mul, val_unitNrd, norm_core o s, Units.val_pow_eq_pow_val, map_pow, norm_pow, diag_val, ev_algebraMap,
        Units.val_inv_eq_inv_val, map_inv₀, norm_inv, unit v s]; simp) l) l
    rwa [map_mul, map_pow, GaussianFoundations.HeckeCharacters₂.pull_diag, one_pow, one_mul] at this
  · have := (far z v).trans_lt (small v s)
    rw [reducedNorm_smul₂, map_sub, map_mul, show ev v (reducedNorm₂ _) = reducedNorm₂ (part v _) from (reducedNorm_map₃ (⟨ev v, by simp⟩ : Adele F →ₐ[F] _) _).symm, e] at this
    simp at this

variable {v : Place F} {χ : Class F →ₜ* Circle}
local notation "K" => v.adicCompletion F

variable (v χ) in
def OnlyAt : Prop := ∀ z : Idele F, arch z.1 = 1 → (∀ w, ‖ev w z.1‖ = 1) → ev v z.1 = 1 → pull χ z = 1

theorem exists_onlyAt (r : Ramified D v) (θ : (Alg D K)ˣ →ₜ* Circle) : ∃ χ, OnlyAt v χ ∧ ∀ a, ‖reducedNorm₂ a.1‖ = 1 → pull χ (det (atPrime v a)) = θ a := by
  let J := ((QuotientGroup.mk' _ : Idele F →* Class F).comp ((det.comp (atPrime v).1).coprod (.id _))).prod (θ.1.comp (.fst _ _))
  let Y := ((size.comp (atPrime v).1).ker.prod (GaussianFoundations.Ideles.level F 1 ⊓ (fin v).ker)).map J
  have : CompactSpace Y := isCompact_iff_compactSpace.1 <| by
    refine IsCompact.image (IsCompact.prod (X := (Alg D K)ˣ) (IsOpenUnits.isOpenEmbedding_unitsVal.isCompact_iff.2 ?_)
      (GaussianFoundations.Ideles.isCompact_level.inter_right (isClosed_eq (continuous_fin v) continuous_const)))
      ((continuous_quot_mk.comp ((continuous_unitNrd.comp (atPrime v).2).fst'.mul continuous_snd)).prodMk θ.2.fst')
    convert r.isCompact_norm_reducedNorm_le_one.of_isClosed_subset (isClosed_eq continuous_reducedNorm₃.norm continuous_const) fun _ => Eq.le
    exact Set.ext fun x => ⟨fun ⟨a, h, e⟩ => e ▸ (size_atPrime a).symm.trans h, fun h =>
      have u := isUnit_reducedNorm₂.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one h)).isUnit; ⟨u.unit, (size_atPrime _).trans h, rfl⟩⟩
  refine (SteinbergRankThree.Analysis.Standard.Density.exists_extension (Y := Y) ⟨(MonoidHom.fst ..).comp Y.subtype, continuous_subtype_val.fst⟩ ?_
    ⟨(MonoidHom.snd ..).comp Y.subtype, continuous_subtype_val.snd⟩).imp fun χ e => ?_
  · rintro ⟨_, ⟨a, z⟩, ⟨h : inorm (det (atPrime v a)) = 1, l, u⟩, rfl⟩ k
    have one : (det (atPrime v a) * z : Idele F) = (1 : Class F) := by_contra fun n =>
      have ⟨χ, n⟩ := Automorphic.Standard.exists_char (by rw [pos_mk, map_mul, h, one_mul]; exact pos_of_U ⟨z, l, rfl⟩) n; n (k χ)
    obtain ⟨b, e : diag b = _⟩ := (QuotientGroup.eq_one_iff _).1 one
    rw [det_atPrime] at e
    have : b.1 = 1 := mixedEmbedding_injective F (by
      simpa only [diag_val, arch_algebraMap, arch_atFin, map_one, Units.val_mul, map_mul, (mem_level.1 l).1, mul_one] using congr(arch ($e).1))
    replace e := congr(ev v ($e).1).symm
    rw [diag_val, this, Units.val_mul, map_mul, ev_atFin, map_one, map_one, show ev v z.1 = 1 from congrArg Units.val u, mul_one] at e
    exact Subtype.ext (Prod.ext one (closure_minimal (Abelianization.commutator_subset_ker θ.1) (isClosed_eq θ.2 continuous_const) (r.mem_closure e)))
  replace e (a z h) : pull χ (det (atPrime v a) * z) = θ a := e ⟨_, (a, z), h, rfl⟩
  exact ⟨fun z a b c => by simpa using e 1 z ⟨one_mem _, mem_level.2 ⟨a, fun w => ⟨b w, (norm_sub_le_max ..).trans (by simp [b])⟩⟩, Units.ext c⟩,
    fun a h => by simpa using e a 1 ⟨(size_atPrime a).trans h, one_mem _⟩⟩

theorem OnlyAt.unramified (h : OnlyAt v χ) {w} (n : w ≠ v) : charAt w χ ≠ 0 := by
  obtain ⟨ϖ, u⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer w
  refine (SteinbergRankThree.Analysis.charAt_eq fun x k => congrArg Subtype.val ?_).trans_ne (pull χ (atFin w ϖ)).coe_ne_zero
  have := h (atFin w (x / ϖ)) (arch_atFin _) (fun t => ?_) (ev_atFin_ne n.symm _)
  · simpa only [map_div, div_eq_one] using! this
  obtain rfl | n := eq_or_ne t w
  · rw [ev_atFin, norm_eq_zpow (n := 0) (by simp [u, k]), zpow_zero]
  · rw [ev_atFin_ne n, norm_one]

theorem OnlyAt.near (h : OnlyAt v χ) {P : ℂ → Prop} (p : ∀ᶠ z in 𝓝 1, P z) :
    ∀ᶠ c in 𝓝 0, ∀ g : AlgebraAdelesˣ, comp arch (g - 1) = c → (∀ w, ‖ev w (det g).1‖ = 1) → part v g = 1 → P (pull χ (det g)) := by
  have c : Continuous fun z => (pull χ (archIdele z) : ℂ) := continuous_subtype_val.comp (χ.2.comp (continuous_quot_mk.comp
    (Units.continuous_map (continuous_withArch continuous_id continuous_const))))
  replace p := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds (c.tendsto' 1 1 (by simp) p)
  have : Continuous fun c : Inf => arch (reducedNorm₂ (1 + Alg.coords.symm fun i => withArch (c i) 0 : AlgebraAdeles)) := continuous_arch.comp (continuous_reducedNorm₃.comp
    (continuous_const.add (Alg.coords.symm.continuous.comp (continuous_pi fun i => continuous_withArch (continuous_apply i) continuous_const))))
  have same (g : AlgebraAdeles) : arch (reducedNorm₂ (1 + Alg.coords.symm fun i => withArch (comp arch (g - 1) i) 0 : AlgebraAdeles)) = arch (reducedNorm₂ g) := by
    let := ((arch : Adele F →+* _).comp (algebraMap F _)).toAlgebra
    let φ : Adele F →ₐ[F] _ := ⟨arch, fun _ => rfl⟩
    exact (reducedNorm_map₃ φ _).symm.trans ((congrArg reducedNorm₂ (Alg.ext_coord fun i => by rw [Alg.coord_map, Alg.coord_map]; simp [φ, comp_apply])).trans (reducedNorm_map₃ φ _))
  filter_upwards [this.tendsto' 0 _ (by simpa using same 1) p]
  rintro _ ⟨u, p, e⟩ g rfl unit one
  have ev (w) : ev w (det g * archIdele u⁻¹).1 = ev w (det g).1 := by simp [archIdele, -map_inv]
  have := h (det g * archIdele u⁻¹) (by simp [archIdele, -map_inv, ← e.trans (same g)]) (by simpa only [ev])
    ((ev v).trans ((reducedNorm_map₃ (⟨GaussianFoundations.Ideles.ev v, by simp⟩ : Adele F →ₐ[F] _) _).symm.trans ((congrArg reducedNorm₂ one).trans (map_one _))))
  rw [map_mul, map_inv, map_inv, mul_inv_eq_one] at this
  exact this ▸ p

end SteinbergForms.Actual.Sign
