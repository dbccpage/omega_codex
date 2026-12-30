import Gln.GaussianModel.SteinbergForms.ConstantLabels.RingLabels
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Cuts
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.Foundations.Limit.StrictConstants

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree MeasureTheory

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K']

theorem Labels.divisible_of_test {a : K.Map Unit Unit} (h : test 1 .fst a.graph = 1) : Divisible 0 a := by
  have e := lat_map (red_map_of_test (θ := 1) (f := .fst) (X := a.graph) (by simp [h]))
  rw [show a.graph.map .fst = ⊤ by simp, lat_top] at e
  refine le_trans ?_ (map_le_ball .snd (lat_le_ball a.graph))
  rw [e]; intro y; simp [mem_act, Lin.Sub.mem_map_fst, Lin.Sub.mem_map_snd, -Lin.Sub.mem_map, lat]; grind

theorem Labels.test_graph {a : K.Map Unit Unit} (h : Divisible 0 a) {θ : ℝ} (pos : 0 < θ) : test θ .fst a.graph = 1 := by
  have e : (lat a.graph).map .fst = ball 0 := (map_le_ball _ (lat_le_ball _)).antisymm fun x m => by
    have := @h (sub.onMap a x)
    simp [mem_act, Lin.Sub.mem_map_fst, -Lin.Sub.mem_map, lat] at this ⊢
    rw [← show (ball 0 : K.Mod Unit).prod (ball 0 : K.Mod Unit) = ball 0 by ext; simp [ball, Unique.forall_iff]]
    exact Lin.Sub.mem_prod.2 ⟨m, this x m rfl⟩
  simp [test, e, len_ball_ball pos.le, pos.ne']

variable [SteinbergRankThree.Datum] {σ : SitedFieldEmbedding K K'} {c : ℝ}

def ConstLabel.map (𝓛 : ConstLabel K Γ Z₀) (h : IsScalingEmbedding σ c) : ConstLabel K' Γ Z₀ :=
  have o {a : Bop K} (l : a.On 𝓛.sites) : On 𝓛.sites (σ.onMap (Bop.val a)).graph := by rw [← Hom.map_graph]; exact σ.on l
  have d {a : Bop K} (l : ‖a‖ ≤ 1) : Divisible 0 (σ.onMap (Bop.val a)) := Labels.divisible_of_test <| by
    rw [← Hom.map_graph]; exact (h.test_eq _ _ one_pos).trans (Labels.test_graph (divisible_zero_iff.2 l) (mul_pos one_pos h.pos))
  RingLabel.toConst (𝓛.toRing.map ((σ.toHom.onEnd Unit).comp Bop.val) fun a => by simpa [Bop.rank, Lin.Map.range] using σ.rk_eq (Bop.val a).range) 𝓛.countable
    (by rintro (Z | γ); exacts [o (𝓛.on_cut Z), o (𝓛.on_move γ)]) (by rintro (Z | γ); exacts [d (𝓛.norm_cut Z), d (𝓛.norm_move γ)])

namespace ConstLabel

variable (𝓛 : ConstLabel K Γ Z₀) (h : IsScalingEmbedding σ c)

@[simp] theorem map_sites : (𝓛.map h).sites = 𝓛.sites := rfl
@[simp] theorem val_map_cut (Z) : Bop.val ((𝓛.map h).cut Z) = σ.onMap (Bop.val (𝓛.cut Z)) := rfl
@[simp] theorem val_map_move (γ) : Bop.val ((𝓛.map h).move γ) = σ.onMap (Bop.val (𝓛.move γ)) := rfl

variable {𝓛} in
theorem LiesOverSubfield.map {k : SubField K} (i : 𝓛.LiesOverSubfield k) : (𝓛.map h).LiesOverSubfield (k.image σ) := ⟨fun Z => ⟨_, i.1 Z, Hom.map_graph ..⟩, fun γ => ⟨_, i.2 γ, Hom.map_graph ..⟩⟩

end ConstLabel

theorem HasLabels.map [l : HasLabels K] (h : IsScalingEmbedding σ c) : HasLabels K' := ⟨fun Γ _ _ _ _ _ _ _ _ m pos fin => (l.out Γ m pos fin).map (·.map h)⟩

open SteinbergRankThree.Limit

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {θ : I → ℝ} {V : ValuedProd 𝒰 K θ} {S : Set Site}

theorem ConstLabel.exists_limit (v : Scaled V) (𝓛 : ∀ i, ConstLabel (K i) Γ Z₀) (s : S.Countable) (l : ∀ i, (𝓛 i).sites ⊆ S) :
    ∃ 𝓜 : ConstLabel V.K Γ Z₀, 𝓜.sites = S ∧ (∀ Z, HasOperatorLimit₂ V (fun i => Bop.val ((𝓛 i).cut Z)) (Bop.val (𝓜.cut Z))) ∧
      ∀ γ, HasOperatorLimit₂ V (fun i => Bop.val ((𝓛 i).move γ)) (Bop.val (𝓜.move γ)) := by
  obtain ⟨e, cut, h⟩ := v.exists_cut s (.of_forall fun i => ⟨(𝓛 i).isCut, fun Z => ⟨((𝓛 i).on_cut Z).mono (l i), (𝓛 i).norm_cut Z⟩⟩)
  have o (γ) : ∀ᶠ i in 𝒰, On S (Bop.val ((𝓛 i).move γ)).graph := .of_forall fun i => ((𝓛 i).on_move γ).mono (l i)
  choose u t d using fun γ => exists_to_zero V (.of_forall v.pos) s (o γ) fun ε pos => .of_forall fun i => (divisible_zero_iff.2 ((𝓛 i).norm_move γ)).near pos
  exact ⟨⟨S, s, e, cut, (h · |>.2.1), (h · |>.2.2), fun γ => .mk (u γ) ⟨0, d γ⟩, fun γ => (t γ).on (o γ), fun γ => divisible_zero_iff.1 (d γ),
    Bop.ext ((t 1).unique .one (by simp [move_one])),
    fun γ Z m => Bop.ext (((t γ).mul (h Z).1).unique ((h _).1.mul (t γ)) (.of_forall fun i => congrArg Bop.val ((𝓛 i).move_cut γ m))),
    fun γ δ => Bop.ext (((t γ).mul (t δ)).unique ((t _).mul (h _).1) (.of_forall fun i => congrArg Bop.val ((𝓛 i).move_mul γ δ)))⟩, rfl, (h · |>.1), t⟩

theorem HasLabels.limit [l : ∀ i, HasLabels (K i)] (v : Scaled V) : HasLabels V.K where
  out Γ _ _ _ _ _ _ _ _ m pos fin := by
    have 𝓛 (i) := ((l i).out Γ m pos fin).some
    have j := Infinite.natEmbedding Site
    choose g _ h using fun i => GaussianFoundations.Limit.exists_into (F := .range j) Set.countable_empty (𝓛 i).countable (by simpa using Set.infinite_range_of_injective j.injective)
    exact (ConstLabel.exists_limit v (fun i => (𝓛 i).perm (g i)) (Set.countable_range j) (by simpa using h)).nonempty

end SteinbergForms
