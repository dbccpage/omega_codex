import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.FibreBasis
import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace RankTwoForms.Congruence.Join
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Descent Heights.Complete
variable {K K' : Lin} {P ι : Type} [Finite ι]

def diag (ι : Type) [Finite ι] (f : K.Map Unit Unit) : K.Map ι ι := .comp (.ofMat (.pull (·, ()))) ((f.right ι).comp (.ofMat (.pull Prod.fst)))

@[simp] theorem diag_apply (f : K.Map Unit Unit) (x) : diag ι f x = fun i => f (fun _ => x i) () := by simp [diag]

@[simp] theorem preimage_diag (f : K.Map Unit Unit) (X : K.Sub Unit) : (diag ι f).preimage (X.pow ι) = (f.preimage X).pow ι := by ext; simp

theorem image_diag (f : K.Map Unit Unit) (X : K.Sub Unit) : (diag ι f).image (X.pow ι) = (f.image X).pow ι := by
  refine le_antisymm (Lin.Map.image_le_iff.2 (by rw [preimage_diag]; gcongr; exact f.gc.le_u_l X)) fun y m => ?_
  choose x m e using fun i => Lin.Map.mem_image.1 (mem_pow.1 m i)
  exact Lin.Map.mem_image.2 ⟨(x · ()), mem_pow.2 m, funext fun i => by simpa using congrFun (e i) ()⟩

variable [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K']

theorem act_diag (f : K.Map Unit Unit) (M : K.Mod Unit) : (diag ι f).act (M.pow ι) = (f.act M).pow ι := by
  rw [Lin.Map.act, Lin.Map.act, ← image_diag]; simp [diag]

variable (γ : Weight P) (σ : SitedFieldEmbedding K K') (T : Set Site) (B : P → K.Sub Unit) (A : P → K'.Sub Unit) (b : K'.Res.Map Unit ι) (θ e ρ : ℝ)

structure Adapted (a : K'.Map Unit Unit) : Prop where
  near : a.act (ball 0) ∈ Set.Icc (ball θ) (ball 0)
  share (J) {N : P → K.Sub Unit} : (∀ z, On Tᶜ (N z)) → ∃ J', exc (red (a.preimage (σ J))) J' ≤ e ∧
    (1 - e) * (γ fun z => exc (b.image J') ((red (A z) ⊔ red (σ (N z))).pow ι)) ≤ (γ fun z => excMod θ J (B z ⊔ N z)) + e * ρ

variable {γ σ T B A b θ e ρ}

theorem Adapted.perm {a} (h : Adapted γ σ T B A b θ e ρ a) {g : Equiv.Perm Site} (x : ∀ s ∈ T, g s = s) (oB : ∀ z, On T (B z)) (oA : ∀ z, On T (A z))
    (ob : On T b.graph) : Adapted γ σ T B A b θ e ρ ((perm g).onMap a) where
  near := by rw [← move_ball g 0, ← move_act]; simpa using h.near
  share J N o := by
    obtain ⟨J', c, l⟩ := h.share (GaussianFoundations.perm g⁻¹ J) (N := fun z => GaussianFoundations.perm g⁻¹ (N z)) fun z => by
      have := On.image (o z) g⁻¹
      rwa [Set.image_compl_eq (Equiv.bijective _), Site.image_of_fix fun s m => Equiv.Perm.inv_eq_iff_eq.2 (x s m).symm] at this
    refine ⟨GaussianFoundations.perm g J', ?_, ?_⟩
    · refine le_of_eq_of_le ?_ (((GaussianFoundations.perm g).excess_hom_eq ..).trans_le c)
      congr 1; rw [← red.map_perm]; simp [Lin.Map.preimage, Hom.map_graph]
    convert l using 4 with z z
    · refine .trans ?_ ((GaussianFoundations.perm g).excess_hom_eq ..)
      congr 1 <;> simp [Lin.Map.image, On.fixed ob x, On.fixed (red.on (oA z)) x]
    · refine .trans ?_ (excMod_perm _ _ θ g)
      simp [On.fixed (oB z) x]

variable {X : Frame K P} {Y : K.Mod Unit} {n : ℕ} {δ : ℝ} {T₀ : Set Site} {φ : K'.Map Unit Unit} {Z : K'.Sub Unit}

theorem exists_adapted (p : Presentation γ T₀ B X Y n δ (e ^ 3 / 2)) (s : IsScalingEmbedding σ 1) (sub₀ : T₀ ⊆ T) (oφ : On T φ.graph) (oX : ∀ z, On T (X.kernel z))
    {b : K'.Res.Map Unit (Fin n)} (range : b.range ≤ (red Z).pow _) (w : s.mod Y ≲ φ.act (ball 0)) (he : e ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioc 0 1) (r : 0 ≤ X.rank)
    (values : (γ fun z => len (s.mod Y) (φ.act (ball 0) ⊔ sub (σ (X.kernel z)))) ≤ e ^ 3 / 2 * δ * X.rank)
    (near : n * len (φ.act (lat Z)) (s.mod Y ⊔ φ.act (ball 1)) ≤ e ^ 3 / 2 * δ) :
    ∃ a : K'.Map Unit Unit, Function.Bijective a ∧ Adapted γ σ T B (fun z => φ.preimage (σ (X.kernel z))) b (e * δ) e (n * X.rank) a := by
  obtain ⟨⟨e0, e1⟩, δ0, δ1⟩ := And.intro he hδ
  have eδ : e * δ ≤ δ := by nlinarith
  have act : (σ.onMap p.map).act (ball 0) = s.mod (p.map.act (ball 0)) := by rw [act_eq_relImage, act_eq_relImage, s.mod_relImage, σ.map_graph]
  have Φ (t) : (diag (Fin n) φ).act (ball t) = (φ.act (ball t)).pow _ := by rw [← act_diag, ball_pow]
  have gY : s.mod (p.map.act (ball 0)) ≤ (s.mod Y).pow _ := by simpa using s.mod.mono p.act_le
  have rY : s.mod p.rel ≤ (s.mod Y).pow _ := by simpa using s.mod.mono p.rel_le
  obtain ⟨a, D, bij, ic, rank, h⟩ := exists_basis (σ.onMap p.map) (diag _ φ) (Z := Z.pow _) (b := b) (by simpa using range) (act ▸ gY) rY (Φ 0 ▸ w.pow)
    (t := e * (e * δ)) (θ := e * δ) (by positivity) (mul_lt_of_lt_one_left (by positivity) e1)
  refine ⟨a, bij, ic, fun J N o => ⟨red (D ⊓ a.preimage (σ J)), ?_, ?_⟩⟩
  · have w₁ : φ.act (lat Z) ≲ s.mod Y ⊔ φ.act (ball 1) := ((lat_within_ball Z 1).act φ).trans_le le_sup_right
    have w₂ : Y.pow _ ≲ p.map.act (ball 0) ⊔ p.rel ⊔ (twist δ Y).pow (Fin n) := (within_twist δ Y).pow.trans_le le_sup_right
    have onto := (s.len_mod _ _ w₂).trans_le ((div_one _).trans_le p.onto)
    replace w₂ := s.mod_within_iff.2 w₂
    simp only [Hom.map_sup, Lax.map_pow, s.mod_twist, div_one] at onto w₂
    have w₃ := w₂.sup_sup (.refl ((φ.act (ball 1)).pow _))
    rw [← pow_sup] at w₃
    have tri := len_triangle _ _ _ w₁.pow w₃
    rw [len_pow _ _ w₁, pow_sup, Nat.card_fin] at tri
    grw [len_sup_right _ _ _ w₂, onto, near] at tri
    rw [lat_pow, act_diag] at rank
    replace rank := rank.trans <| (len_mono_right _ (by
      rw [act, ← act_ball, Φ, ← sup_assoc, Lax.map_pow]; gcongr; linarith) (w₁.pow.trans w₃)).trans tri
    have : 1 - rk D ≤ e := le_of_mul_le_mul_left (a := e * (e * δ)) (by simp at rank; linarith) (by positivity)
    grw [red.excess_spec_le, excess_inf_le₂, excess_self₃, ← this, le_top (a := a.preimage _)]; simp [exc]
  have wr : p.rel ≲ (twist δ Y).pow _ := p.rel_le.trans_within (within_twist δ Y).pow
  have key (z) : (e * δ - e * (e * δ)) * exc (b.image (red (D ⊓ a.preimage (σ J)))) ((red (φ.preimage (σ (X.kernel z))) ⊔ red (σ (N z))).pow _) ≤
      e * δ * excMod (e * δ) J (B z ⊔ N z) + len p.rel ((twist δ Y ⊔ sub (X.kernel z)).pow _) + n * len (s.mod Y) (φ.act (ball 0) ⊔ sub (σ (X.kernel z))) := by
    have oN := σ.on (o z); have oK := σ.on (oX z); have om := p.on_map; have oz := o z
    have im : p.map.image (B z ⊔ N z) ≤ (X.kernel z ⊔ N z).pow _ := by
      rw [Lin.Map.image_sup, pow_sup]
      refine sup_le_sup (p.image_le z) ?_
      simpa [relImage_bot, Lin.Map.image] using (flat_of_tensor (N z)).relImage_sup_le (X := ⊥) (R := p.map.graph) (by sites) (by sites)
    have pre : φ.preimage (σ (X.kernel z ⊔ N z)) ≤ φ.preimage (σ (X.kernel z)) ⊔ σ (N z) := by
      simpa [Lin.Map.preimage, sup_comm] using (flat_of_tensor (σ (N z))).relImage_sup_le (X := σ (X.kernel z)) (R := φ.graph.relSymm) (by sites)
        (by sites [Class.relSymm _ oφ])
    refine le_trans ?_ ((h _ (inf_le_left (b := a.preimage (σ J))) (σ (B z ⊔ N z)) ((σ (X.kernel z ⊔ N z)).pow _)
      (by simpa [Lin.Map.image, Hom.map_graph] using σ.mono im)).trans (add_le_add_three ?_ ?_ ?_))
    · rw [preimage_diag, Lax.map_pow, ← red.map_sup_of_indep (by unfold Lin.Map.preimage; sites)]
      gcongr; nlinarith
    · rw [← mul_excMod .., ← (mul_one (e * δ) ▸ s.excMod_eq J _ (s := e * δ) :)]
      gcongr; exact a.gc.l_le inf_le_right
    · have wz : p.rel ≲ (twist δ Y ⊔ sub (X.kernel z)).pow _ := wr.trans_le (by gcongr; simp)
      rw [← div_one (len p.rel _), ← s.len_mod _ _ wz]
      refine len_mono_right _ ?_ (s.mod_within_iff.2 wz)
      simp only [Hom.map_sup, Lax.map_pow, s.mod_twist, div_one, pow_sup, s.mod_sub]; gcongr; simp
    · rw [Φ, Lax.map_pow, ← pow_sup, len_pow _ _ (w.trans_le le_sup_left), Nat.card_fin]; gcongr; simp
  have b₁ : Bdd fun z => len p.rel ((twist δ Y ⊔ sub (X.kernel z)).pow _) :=
    .of_le (fun _ => len_nonneg ..) (fun _ => len_mono_right _ (by gcongr; simp) wr)
  have b₂ : Bdd fun z => len (s.mod Y) (φ.act (ball 0) ⊔ sub (σ (X.kernel z))) := .of_le (fun _ => len_nonneg ..) fun _ => len_mono_right _ le_sup_left w
  have b₃ : Bdd fun z => excMod (e * δ) J (B z ⊔ N z) := .of_le (fun _ => excMod_nonneg _ _ (by positivity)) fun _ => excMod_le_rk _ _ (by positivity)
  have mean := γ.mono' (by fun_prop) (by fun_prop) key
  simp (disch := fun_prop) only [γ.map_add, γ.const_mul] at mean
  grw [p.share, values] at mean
  refine le_of_mul_le_mul_left (a := e * δ) ?_ (by positivity)
  have : 0 ≤ (1 - e) * (e ^ 2 * δ * (n * X.rank)) := mul_nonneg (by linarith) (by positivity)
  linarith

end RankTwoForms.Congruence.Join
