import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.SubmodulesModuloSubspace

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square Taylor

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) (F : Q.Factor) {ι κ : Type} [Finite ι] [Finite κ] {θ ε ℓ h : ℝ} {u : Posn} {S : Set Site} {α ψ ψ' : Posn → ℝ}

theorem thinStripFilter_le_thin : shortThinStrips ≤ Square.thin := tendsto_strip_thin

instance : shortThinStrips.NeBot := map_neBot

theorem eventually_shortThinStrips_iff {p : (Posn → ℝ) → Prop} : (∀ᶠ α in shortThinStrips, p α) ↔ ∃ δ > 0, ∀ ℓ h, 0 < ℓ → ℓ ≤ δ → 0 < h → h ≤ δ → p (strip 0 ℓ h) := by
  rw [shortThinStrips, eventually_map, (nhdsGT_basis_Ioc (0 : ℝ)).prod_self.eventually_iff]; simp

theorem eventually_thinStripFilter_iff {p : (Posn → ℝ) → Prop} :
    (∀ᶠ α in shortThinStrips, p α) ↔ ∃ δ > 0, ∀ ℓ h, 0 < ℓ → sideOf ℓ ≤ δ → 0 < h → h ≤ δ → p (strip 0 ℓ h) := eventually_shortThinStrips_iff.trans
  ⟨fun ⟨δ, d, k⟩ => ⟨δ, d, fun ℓ h a b => k ℓ h a ((le_sideOf ℓ).trans b)⟩, fun ⟨_, d, k⟩ =>
    ⟨_, volOf_pos d, fun ℓ h a b c e => k ℓ h a ((sideOf_le_iff d.le).2 b) c (e.trans (volOf_le d.le))⟩⟩

theorem eventually_wide (S : Set Site) (w : ℝ) : ∀ᶠ F in wide Q S, w ≤ F.width := mem_inf_of_left (preimage_mem_comap (mem_atTop w))

theorem eventually_off (S : Set Site) : ∀ᶠ F in wide Q S, S ⊆ F.sitesᶜ := mem_inf_of_right fun _ h => h.subset_compl_left

theorem eventually_wide_iff {p : Q.Factor → Prop} : (∀ᶠ F in wide Q S, p F) ↔ ∃ w, ∀ F : Q.Factor, w ≤ F.width → Disjoint F.sites S → p F := by
  rw [wide, ((atTop_basis.comap _).inf_principal _).eventually_iff]; simp

theorem wide_anti {S'} (l : S ⊆ S') : wide Q S' ≤ wide Q S := inf_le_inf_left _ (principal_mono.2 fun _ h => h.mono_right l)

theorem wide_neBot (c : S.Countable) : (wide Q S).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  have ⟨w, h⟩ := eventually_wide_iff.1 m; (Q.exists_factor c w).imp fun F k => h F k.1 k.2.symm

structure IsProfileOfMassLeWidth (α : Posn → ℝ) : Prop where
  profile : Profile α
  pos : 0 < mass α
  le : mass α ≤ F.width

theorem eventually_isProfileOfMassLeWidth : ∀ᶠ α in shortThinStrips, IsProfileOfMassLeWidth F α := thinStripFilter_le_thin <| by
  filter_upwards [eventually_thin one_pos, eventually_mass_le F.width_pos] with _ t m using ⟨t.1, t.pos, m⟩

namespace HugePrime

abbrev probe (α : Posn → ℝ) (u : Posn) : Φ.K.Sub Unit := Φ.far (fun t => F.K (shift t α)) u

instance : HasLim fun i => F.K (shift (u + (Φ.p i).frob) α) := .of_on F.countable fun _ => F.on_K _

theorem on_sites_testObject (α u) : On F.sites (Φ.probe F α u) := Φ.limit.on_lim (.of_forall fun _ => F.on_K _)

theorem testSubspace_copy (g α u) : Φ.probe (F.copy g) α u = perm g (Φ.probe F α u) := by simp [probe, far]

theorem testSubspace_shift (s α u) : Φ.probe F (shift s α) u = Φ.probe F α (s + u) := by simp [probe, far, add_assoc]

theorem corank_eq_mass_div_width (p : Profile α) (m : mass α ≤ F.width) (u) : 1 - rk (Φ.probe F α u) = mass α / F.width := by
  rw [probe, far, Φ.limit.rk_lim_eq (c := 1 - mass α / F.width) (tendsto_const_nhds.congr fun i => ?_), sub_sub_cancel]
  rw [← mass_shift, ← F.corank_kernel_eq_mass_div_width (p.shift _) (by simpa), sub_sub_cancel]

theorem scale_pos (u : Posn) : 0 < Φ.unit * exp u.1 := mul_pos Φ.unit_pos (exp_pos u.1)

theorem depth_nonneg (p : 0 ≤ ψ u) : 0 ≤ Φ.depth ψ u := mul_nonneg (Φ.scale_pos u).le p

theorem depth_mono (l : ψ u ≤ ψ' u) : Φ.depth ψ u ≤ Φ.depth ψ' u := mul_le_mul_of_nonneg_left l (Φ.scale_pos u).le

@[fun_prop] theorem continuous_depth (c : Continuous ψ) : Continuous (Φ.depth ψ) := by unfold depth; fun_prop

variable {F} {Z Z' : L.Sub ι} {R R' : Φ.K.Mod ι}

theorem outside_eq : Φ.outside F ψ α Z R u =
    F.width / mass α / (Φ.unit * exp u.1) * len (lat (Φ.old Z)) (R ⊔ ball (Φ.depth ψ u) ⊔ sub ((Φ.probe F α u).pow ι)) := by
  rw [outside, sup_right_comm]; ring

theorem outside_of_zero (z : ψ u ≤ 0) : Φ.outside F ψ α Z R u = 0 := by
  rw [outside, len_of_le, mul_zero, zero_div]
  exact le_sup_of_le_right ((lat_le_ball _).trans (ball_le_ball (mul_nonpos_of_nonneg_of_nonpos (Φ.scale_pos u).le z)))

theorem outside_copy (g) : Φ.outside (F.copy g) ψ α (perm g Z) (move g R) u = Φ.outside F ψ α Z R u := by
  rw [outside_eq, outside_eq, ← len_move g (lat (Φ.old Z)), testSubspace_copy, baseSubspace_perm]; simp [move_sub]

variable (a : IsProfileOfMassLeWidth F α)
include a

theorem weight_pos (u : Posn) : 0 < F.width / mass α / (Φ.unit * exp u.1) := div_pos (div_pos F.width_pos a.pos) (Φ.scale_pos u)

theorem outside_nonneg : 0 ≤ Φ.outside F ψ α Z R u := by rw [outside_eq]; exact mul_nonneg (Φ.weight_pos a u).le (len_nonneg ..)

theorem outside_mono (z : Z ≤ Z') (r : R' ⊔ ball (Φ.depth ψ' u) ≤ R ⊔ ball (Φ.depth ψ u)) : Φ.outside F ψ α Z R u ≤ Φ.outside F ψ' α Z' R' u := by
  have := Φ.weight_pos a u
  rw [outside_eq, outside_eq]; gcongr _ * len (lat (Φ.old ?_)) (?_ ⊔ _)

theorem len_testSubspace (r : Lies F.sitesᶜ R) (r' : Lies F.sitesᶜ R') (w : R ≲ R' := by within) :
    F.width / mass α * len R (R' ⊔ sub ((Φ.probe F α u).pow ι)) = len R R' := by
  rw [len_sup_pow (Φ.on_sites_testObject F α u) r r', Φ.corank_eq_mass_div_width F a.1 a.le]; field [a.pos.ne', F.width_ne_zero]

theorem outside_le_add' (r : Lies F.sitesᶜ R) (r' : Lies F.sitesᶜ R') (w : R ≲ R' ⊔ ball 0 := by within) :
    Φ.outside F ψ' α Z R' u ≤ Φ.outside F ψ α Z R u + len (R ⊔ ball (Φ.depth ψ u)) (R' ⊔ ball (Φ.depth ψ' u)) / (Φ.unit * exp u.1) := by
  have := Φ.weight_pos a u
  grw [outside_eq, outside_eq, len_triangle _ (R ⊔ ball (Φ.depth ψ u) ⊔ sub ((Φ.probe F α u).pow ι)) _ (by within) (by within),
    len_sup_of_le le_sup_right, ← Φ.len_testSubspace (u := u) (R := R ⊔ _) (R' := R' ⊔ ball _) a (by sites) (by sites)]
  exact le_of_eq (by ring)

theorem outside_le_add (r : Lies F.sitesᶜ R) (r' : Lies F.sitesᶜ R') (l : R ≤ ball 0) :
    Φ.outside F ψ α Z R' u ≤ Φ.outside F ψ α Z R u + len R (R' ⊔ ball (Φ.depth ψ u)) / (Φ.unit * exp u.1) := by
  simpa only [len_sup_sup_right] using Φ.outside_le_add' (ψ := ψ) (ψ' := ψ) (u := u) (Z := Z) a r r'

theorem outside_le_add_depth (r : Lies F.sitesᶜ R) : Φ.outside F ψ' α Z R u ≤ Φ.outside F ψ α Z R u + Nat.card ι * |ψ' u - ψ u| := by
  rcases le_total (ψ' u) (ψ u) with l | l
  · exact (Φ.outside_mono a le_rfl (by grw [Φ.depth_mono l])).trans (le_add_of_nonneg_right (by positivity))
  have := Φ.scale_pos u; have := Φ.unit_pos
  grw [Φ.outside_le_add' (ψ := ψ) a r r, sup_comm R, sup_comm R, len_sup_right _ _ _ (by within), len_ball_ball (Φ.depth_mono l), abs_of_nonneg (sub_nonneg.2 l)]
  exact le_of_eq (by unfold depth; field_simp)

theorem outside_le_card (r : Lies F.sitesᶜ R) (p : 0 ≤ ψ u) : Φ.outside F ψ α Z R u ≤ Nat.card ι * ψ u := by
  simpa [Φ.outside_of_zero (ψ := 0) le_rfl, abs_of_nonneg p] using Φ.outside_le_add_depth (ψ := 0) (ψ' := ψ) (u := u) (Z := Z) a r

theorem outside_sup_le : Φ.outside F ψ α (Z ⊔ Z') R u ≤ Φ.outside F ψ α Z R u + Φ.outside F ψ α Z' R u := by
  have := Φ.weight_pos a u
  simp only [outside_eq]; grw [lat_embed_sup, len_sup_le _ _ _ (by within), mul_add]

theorem outside_map_le (f : Mat ι κ) : Φ.outside F ψ α (Z.map f) (R.map f) u ≤ Φ.outside F ψ α Z R u := by
  have := Φ.weight_pos a u
  simp only [outside_eq]; rw [lat_embed_map, len_map _ _ _ (by within)]; gcongr
  rw [← Lin.Sub.map_le_iff]; simp only [Lin.Sub.map_sup, Lax.map_pow]; grw [map_ball_le, Lin.Sub.map_le_iff.2 (pow_le_comap (sub (Φ.probe F α u)) f)]

theorem outside_comap {R : Φ.K.Mod κ} (r : Lies F.sitesᶜ R) (f : Mat ι κ) :
    Φ.outside F ψ α Z ((R ⊔ ball (Φ.depth ψ u)).comap f) u = Φ.outside F ψ α (Z.map f) R u := by
  simp only [outside_eq]
  rw [lat_embed_map, len_map _ _ _ (by within), sup_eq_left.2 ((ball_le_comap f _).trans (comap_mono f le_sup_right)),
    Taylor.comap_sup_pow (Φ.on_sites_testObject F α u) (by sites)]

theorem outside_inf_le (r : Lies F.sitesᶜ R) (r' : Lies F.sitesᶜ R') :
    Φ.outside F ψ α Z (R ⊓ (R' ⊔ ball (Φ.depth ψ u))) u ≤ Φ.outside F ψ α Z R u + Φ.outside F ψ α Z R' u := by
  have := Φ.weight_pos a u
  simp only [outside_eq]
  grw [inf_comm R, inf_sup_assoc_of_le _ le_sup_right, inf_comm, Taylor.inf_sup_pow (Φ.on_sites_testObject F α u) (by sites) (by sites), len_inf_le _ _ _ (by within), mul_add]

theorem outside_le_jets {P} {A : Posn → L.Sub ι} (f : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (p : 0 ≤ ψ u)
    (h : ∀ᶠ t in Posn.atTop, F.jets (shift t α) Z (A t) ≤ ε) : Φ.outside F ψ α Z (lat (Φ.far A u)) u ≤ ε * ψ u := by
  rcases p.eq_or_lt with p | p
  · simp [Φ.outside_of_zero p.ge, ← p]
  have k : Q.IsFn ⊤ fun t => F.K (shift t α) := .K F a.1
  have e := Φ.excess_far_le (ε := ε * mass α / F.width) (.const (P := ⊤) (X := Z) trivial) (f.toTop.sup (k.pow (κ := ι))) (h.mono fun t h => by
    rwa [Factor.jets, mass_shift, div_le_iff₀ a.pos, ← le_div_iff₀' F.width_pos] at h) u
  rw [Φ.far_sup f k.pow, Φ.far_pow k, far_const] at e
  have d : 0 < Φ.depth ψ u := mul_pos (Φ.scale_pos u) p
  have := Φ.weight_pos a u
  have s := Φ.outside_inf_le (ψ := ψ) (Z := Z) (u := u) a (lies_sub.2 (Φ.on_far f o u)) (lies_ball _ 0)
  rw [sup_eq_left.2 (ball_le_ball d.le)] at s; refine s.trans ?_
  grw [outside_eq, outside_eq, len_of_le (Z := ball 0 ⊔ _ ⊔ _) (le_sup_of_le_left (le_sup_of_le_left (lat_le_ball (Φ.old Z)))), sup_right_comm, ← Hom.map_sup, ← mul_excMod _ _ d,
    reducedExcess_le_excess _ _ d, e, depth]
  exact le_of_eq (by field [a.pos.ne', F.width_ne_zero, Φ.unit_pos.ne'])

end HugePrime
end RankTwoForms.Integers
