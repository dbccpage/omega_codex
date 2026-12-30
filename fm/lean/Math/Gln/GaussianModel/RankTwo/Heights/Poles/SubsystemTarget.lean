import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.NearlyAgreeingLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {Y L : K.Mod Unit} {θ Λ : ℝ}

theorem len_kernel_le (z : 0 ≤ θ) (l : twist θ Y ≤ L) (A B) : len Y (L ⊔ sub A) ≤ len Y (L ⊔ sub B) + θ * exc B A := by
  have a : Y ≲ L := ⟨θ, l⟩
  have b : twist θ (Y ⊔ L ⊔ sub A) ≤ L ⊔ sub A := by simp only [Hom.map_sup]; grw [l, twist_le L z, twist_le _ z]; simp
  have c : twist θ ((Y ⊔ L ⊔ sub A) ⊓ sub B) ≤ L ⊔ sub A := ((twist θ).mono inf_le_left).trans b
  have : (Y ⊔ L ⊔ sub A) ⊓ sub B ≲ L ⊔ sub A := ⟨θ, c⟩
  have d : Y ⊓ (L ⊔ sub B) ≤ (Y ⊔ L ⊔ sub A) ⊓ sub B ⊔ L := by
    rw [inf_sup_assoc_of_le _ (by order)]; order
  grw [len_mono_right Y (inf_le_right (a := L ⊔ sub B) (b := L ⊔ sub A)), len_inf_eq .., len_mono_left d _, len_sup_of_le le_sup_left,
    len_le_add_of_inf A z c, len_of_le (Z := L ⊔ sub A) (Y := _ ⊓ sub A) (inf_le_right.trans le_sup_right), zero_add, span_le_iff.2 inf_le_right]

theorem lenHull_kernel_le (w : Weight P) {V V' : P → K.Sub Unit} (l : Y ≤ L) (e : (w fun z => exc (V' z) (V z)) = 0) (z : 0 ≤ θ) (p : 0 ≤ Λ) :
    w.lenHull Λ Y (vanish L V fun _ => θ) ≤ w.lenHull Λ Y (vanish L V' fun _ => θ) := by
  refine (w.lenHull_le_lenHull_add (ε := Λ * (θ * w fun z => exc (V' z) (V z))) fun J i _ => ?_).trans_eq (by rw [e, mul_zero, mul_zero, add_zero])
  have := bdd_len J (vanish L V' fun _ => θ)
  rw [← mul_add, Weight.lenShare, Weight.lenShare, ← Weight.const_mul (c := θ) .., ← Weight.map_add ..]
  exact mul_le_mul_of_nonneg_left (w.mono (fun x => len_kernel_le z ((twist θ).mono (i.trans l)) (V x) (V' x)) (bdd_len ..)) p

theorem lenHull_vanish_le_add_mean (w : Weight P) (V : P → K.Sub Unit) (l : Y ≤ L) (b : Y ≲ ball 0) (z : 0 ≤ θ) (p : 0 ≤ Λ) : w.lenHull Λ Y (vanish Y V fun _ => θ) ≤
    w.lenHull Λ Y (vanish L V fun _ => θ) + Λ * w fun z => θ * exc (span Y) (V z) - len Y (vanish L V (fun _ => θ) z) := by
  refine w.lenHull_le_lenHull_add fun J i _ => ?_
  have := bdd_len Y (vanish L V fun _ => θ); have := bdd_len J (vanish L V fun _ => θ)
  rw [← mul_add, Weight.lenShare, Weight.lenShare, ← Weight.map_add ..]
  refine mul_le_mul_of_nonneg_left (w.mono (fun x => ?_) (bdd_len ..)) p
  simp only [vanish]
  linarith [len_target_le_of_le i l (le_refl (V x)) b ⟨z, le_rfl⟩]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

theorem exists_target : ∃ C > 0, ∀ {i H θ η T} {N B N' : E.Sub Unit} {A A'}, 𝓛.HasSize i H (sys (Fun.const E N) A) → 𝓛.neutral B → B ≤ N →
    (surface S j).field A' → On T N → On T B → On T A → On Tᶜ N' → On Tᶜ A' → 0 < θ → 0 < η → C * H ≤ η * (η * θ) →
    𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u (sys (Fun.const E (B ⊓ N')) (A ⊔ A')) Y → ∀ V, 𝓛.Values u (A ⊔ A') V → ∀ Λ ≥ 0,
      Y.hullAt 𝓛.Q.w θ Λ ≤ 𝓛.Q.w.lenHull Λ (lat (𝓛.emb u (B ⊓ N'))) (vanish (lat (𝓛.emb u (N ⊓ N'))) V fun _ => θ) / θ +
        Λ * η * exc (Fun.const E (N ⊓ N')) (A ⊔ A') := by
  obtain ⟨C, C0, liou⟩ := 𝓛.liouville
  refine ⟨C, C0, fun {i H θ η T N B N' A A'} h b l a' oN oB oA oN' oA' p e small => ?_⟩
  obtain ⟨n, a, r, h⟩ := Sizes.hasSize_sys.1 h
  choose V v oV using fun u => 𝓛.exists_values_on u a oA
  let d u z := θ * exc (𝓛.emb u B) (V u z) - len (lat (𝓛.emb u B)) (vanish (lat (𝓛.emb u N)) (V u) (fun _ => θ) z)
  have le (u) : lat (𝓛.emb u B) ≤ lat (𝓛.emb u N) := by gcongr
  have mem (u z) : d u z ∈ Icc 0 θ := by
    have := len_le_of_sub_le (C := V u z) p.le (le_sup_of_le_left ((twist θ).mono (le u))) le_sup_right
    exact ⟨sub_nonneg.2 (by simpa [vanish] using this), (sub_le_self _ (len_nonneg ..)).trans (mul_le_of_le_one_right p.le ((excess_le_rk₂ ..).trans (rk_le_one _)))⟩
  have bdd (u) : Bdd (d u) := .of_mem (mem u)
  refine (Legs.Likely.of_mean (f := fun u => 𝓛.Q.w (d u) / θ) (t := η * exc (Fun.const E N) A) (fun u => div_nonneg (𝓛.Q.w.mem_Icc (mem u)).1 p.le)
    (by positivity) (fun mean m => ?_) ((Bdd.of_mem fun u => 𝓛.Q.w.mem_Icc (mem u)).div_const _)).mono fun u k => ?_
  · convert (liou mean m _ i _ _ N B _ 1 θ _ n l inf_le_left h (𝓛.of_neutral b i) zero_le_one p fun u => (Huge.Values.const N).inf (v u)).trans ?_ with u
    · have := bdd_len (lat (𝓛.emb u B)) (vanish (lat (𝓛.emb u N)) (V u) fun _ => θ) (by within_all [le u])
      rw [unnormalisedHull_inf_kernel (by simp) zero_le_one |>.symm.trans (by rw [← inf_assoc, inf_of_le_left ((Fun.const E).mono l)]),
        unnormalisedHull_inf_kernel (by simp) zero_le_one, unnormalisedHull_of_le_one (by simp) zero_le_one le_rfl,
        Weight.lenHull_congr (C := vanish (lat (𝓛.emb u N)) (V u) fun _ => θ) _ fun z =>
          inf_vanish (N := 𝓛.emb u N) (M := lat _) ((le u).trans inf_le_left) inf_le_left, Weight.lenHull_of_le_one _ _ _ (by simp),
        ← (v u).share_emb Huge.w_mem, Weight.map_sub .., Weight.const_mul ..]
      field_simp; rfl
    · rw [div_le_iff₀ p]; linear_combination exc (Fun.const E N) A * small
  obtain ⟨V', v', oV'⟩ := 𝓛.exists_values_on u a' oA'
  have := v'.hasLim; have := (v u).hasLim
  intro Y red W w Λ q
  obtain ⟨U, o, rfl⟩ := Huge.reduces_iff.1 red
  have := o.hasLim
  have sub : lat (𝓛.emb u (B ⊓ N')) ≤ lat (𝓛.emb u (N ⊓ N')) := by gcongr
  have x := (lenHull_kernel_le _ le_rfl (((𝓛.generic_points u).mean_excess₂ ((v u).sup v').points o.points).trans (by simp)) p.le q).trans <|
    (lenHull_vanish_le_add_mean 𝓛.Q.w _ sub (by within) p.le q).trans <|
    add_le_add (lenHull_kernel_le _ sub (((𝓛.generic_points u).mean_excess₂ w.points ((v u).sup v').points).trans (by simp)) p.le q) le_rfl
  have y := ((v'.reduces N').isLattice.hasRank Huge.w_mem).le.mean_mul_le (fun z => (mem u z).1) (bdd u)
  have oN₁ : On T (𝓛.emb u N) := by simpa
  have oB₁ : On T (𝓛.emb u B) := by simpa
  have oN₂ : On Tᶜ (𝓛.emb u N') := by simpa
  rw [Weight.congr _ (g := fun z => d u z * (sampledSystem₂ (𝓛.emb u N') V').rank z) fun z => ?_] at x
  · rw [Samp.hullAt_sampled, Weight.hullAt, (Fun.const E).map_inf, excess_inf_sup_of_on_compl₂ (by simpa) oA (by simpa) oA', div_add' _ _ _ p.ne']
    rw [div_le_iff₀ p] at k
    rw [Sys.rank_sys] at y
    have := exc_nonneg (Fun.const E N') A'
    gcongr
    linear_combination x + Λ * y + Λ * exc (Fun.const E N') A' * k
  have := len_smul_target_right (oV u z) (oV' z) (lat (𝓛.emb u N')) (lat (𝓛.emb u B)) (twist θ (lat (𝓛.emb u N))) (w := by have := le u; within)
  simp only [smul_eq_mul, ValuedField.mul_twist, Lin.Sub.pow_unit, span_lat] at this
  rw [lat_mul_lat, lat_mul_lat, inf_comm, inf_comm (𝓛.emb u N')] at this
  simp only [Hom.map_inf, span_lat, vanish, this, excess_inf_sup_of_on_compl₂ oB₁ (oV u z) oN₂ (oV' z), Samp.rank_sampledSystem, d]
  ring

end RankTwoForms.Heights.Poles
