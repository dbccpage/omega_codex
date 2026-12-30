import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.DistantTranslates
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Defs

noncomputable section

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Stars Filter Topology Finset Picard.Wild

variable {E Ω : Lin} [Tensor E] [Tensor Ω] {𝒰 : Ultrafilter ℕ} {ι : Type}

structure Ends (c : SitedFieldEmbedding (FieldUltrapower 𝒰 E) Ω) (x : ℕ → E.Sub Unit) (X : Ω.Sub Unit) : Prop where
  has : HasLim x
  eq : X = c (ulim 𝒰 x)

namespace Ends

variable {c : SitedFieldEmbedding (FieldUltrapower 𝒰 E) Ω} {x y : ℕ → E.Sub Unit} {X Y : Ω.Sub Unit}

theorem inf : Ends c x X → Ends c y Y → Ends c (fun n => x n ⊓ y n) (X ⊓ Y) := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by simp [a, b]⟩
theorem sup : Ends c x X → Ends c y Y → Ends c (fun n => x n ⊔ y n) (X ⊔ Y) := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by simp [a, b]⟩
theorem move (g) : Ends c x X → Ends c (fun n => perm g (x n)) (perm g X) := fun ⟨_, a⟩ => ⟨inferInstance, by simp [a]⟩

theorem tendsto : Ends c x X → Ends c y Y → Tendsto (fun n => exc (x n) (y n)) 𝒰 (𝓝 (exc X Y)) := fun ⟨_, a⟩ ⟨_, b⟩ => by
  simpa [a, b] using tendsto_exc_ultralimit 𝒰 x y

theorem finset {x : ι → ℕ → E.Sub Unit} {X : ι → Ω.Sub Unit} (h : ∀ i, Ends c (x i) (X i)) (s : Finset ι) :
    Ends c (fun n => s.inf (x · n)) (s.inf X) ∧ Ends c (fun n => s.sup (x · n)) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => simp only [inf_empty, sup_empty]; exact ⟨⟨inferInstance, by simp⟩, inferInstance, by simp⟩
  | cons a s _ k => simp only [inf_cons, sup_cons]; exact ⟨(h a).inf k.1, (h a).sup k.2⟩

end Ends

variable [Datum] [Complete E] [IsRich E] [Complete Ω] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K}
  {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {F : S.Ground} {k : 𝔾 → ℝ} {s : ℕ → ℝ}

theorem exact_far (𝓜 : Model W σ) (f : 𝓜.v.toGround.Hom F) (l : SitedFieldEmbedding Ω E) (j : SitedFieldEmbedding K E) (comm : ∀ X : K.Sub Unit, l (f.emb (𝓜.const X)) = j X)
    (h : WideFramesNearlyContain ((fun T => (f.frame T).map l) '' 𝓜.v.frames) k) (top : Tendsto s 𝒰 atTop) : Exact (𝓜.base.extend (far σ j 𝒰 s)).v.toGround k := by
  let B := 𝓜.base.extend (far σ j 𝒰 s)
  let U (T n) := (f.frame (𝓜.flow (s n) T)).map l
  have mem {T} (m : T ∈ 𝓜.v.frames) (n) := Model.flow_mem (s n) m
  have sites {T} (m : T ∈ 𝓜.v.frames) (n) : (U T n).sites = T.sites := (f.sites_eq (mem m n)).trans (Model.flow_sites _ m)
  have width {T} (m : T ∈ 𝓜.v.frames) (n) : (U T n).width = Real.exp (s n) * T.width := by simp [U, f.width_eq (mem m n), Model.flow_width _ m]
  have unit {T} (m : T ∈ 𝓜.v.frames) (n) : (B.ground.frame T).unit = (U T n).unit * Real.exp (s n) ^ 2 := by
    have a := B.ground.unit_eq m; have b := f.unit_eq (mem m n)
    simp only [Scaling.one_scale, one_pow, mul_one] at a b
    rw [a, ← Model.flow_unit (s n) m, ← b]; rfl
  have ends {X : K.Sub Unit} {Y : ℕ → 𝓜.Fn.Sub Unit} (c : ∀ n, 𝓜.v.const (Y n)) (e : ∀ n, 𝓜.base.down (Y n) = σ (Z.real (s n)) X) :
      Ends B.const (fun n => l (f.emb (Y n))) (B.const (B.base X)) := by
    rw [show (fun n => l (f.emb (Y n))) = fun n => j.comp (σ (Z.real (s n))) X from
      funext fun n => by rw [← Base.const_down (A := 𝓜.base) (c n), e]; exact comm _]
    exact ⟨inferInstance, congrArg _ (far_apply ..)⟩
  have space {T} (m : T ∈ 𝓜.v.frames) : Ends B.const (fun n => (U T n).space) (B.ground.frame T).space := by
    simpa only [U, Frame.map_space, ← f.map_space (mem m _), B.space_eq m] using ends (fun n => 𝓜.v.const_space (mem m n)) fun _ => Model.flow_space _ m
  have diagonal {T T' ψ} (m : T ∈ 𝓜.v.frames) (m' : T' ∈ 𝓜.v.frames) (d : Disjoint T.sites T'.sites) (w : 𝓜.S.Wide T ψ) (w' : 𝓜.S.Wide T' ψ) :
      Ends B.const (fun n => (U T n).D (U T' n) (Real.exp (s n) • ψ)) ((B.ground.frame T).D (B.ground.frame T') ψ) := by
    have e (n) := f.map_D_wide (mem m n) (mem m' n) (((𝓜.sym _).disjoint m m').2 d) ((𝓜.sym _).wide le_rfl m w) ((𝓜.sym _).wide le_rfl m' w')
    simp only [Weil.app_Fr, Scaling.one_app] at e
    simpa only [U, Frame.D_map, (e _).2, B.D_eq m m' d w w'] using ends (fun n => (e n).1) fun _ => Model.flow_D _ m m' d w w'
  obtain ⟨A, c, w, pos, frame, h⟩ := h
  obtain ⟨T, m, rfl⟩ := 𝓜.v.exists_frame pos
  let R := ⋃ n, (A (U T n)).sites
  have countable : R.Countable := Set.countable_iUnion fun _ => Pair.countable _
  have sub (n) : (A (U T n)).sites ⊆ R := Set.subset_iUnion (fun n => (A (U T n)).sites) n
  have inside : T.sites ⊆ R := by simpa only [frame, sites m] using (A (U T 0)).subset.trans (sub 0)
  have off (a n) := On.mono ((A (U T n)).on_N a) (sub n)
  have has (a) := HasLim.of_on countable (off a)
  refine ⟨⟨B.ground.frame T, fun a => B.const (ulim 𝒰 fun n => (A (U T n)).N a), R, countable, (B.ground.sites_eq m).trans_subset inside, fun a => ?_,
    fun a => B.const.on (on_ultralimit (.of_forall (off a)))⟩, c, B.ground.mem m, fun _ => B.const_eq.ge (B.const.range_self _), fun V ε p => ?_⟩
  · have := (space m).has
    exact (B.const.mono (ultralimit_mono₄ (.of_forall fun n => by simpa only [frame] using (A (U T n)).le a))).trans_eq (space m).eq.symm
  obtain ⟨t, thin, h⟩ := h V ε p
  refine ⟨_, inter_mem thin ((tendsto_peak_thin.const_mul 𝓜.S.bound).eventually_le_const (u := min 1 T.width) (by simpa)), fun ι _ r a u α lt small => ?_⟩
  obtain ⟨T₀, m₀, rfl⟩ := 𝓜.v.exists_frame ((Nat.cast_nonneg _).trans_lt lt)
  obtain ⟨g, apart, root⟩ := exists_copies ι Set.countable_empty countable T₀.countable (by simp)
  let L (i) := (T.translate (u i)).move (g i)
  have leaf (i) : L i ∈ 𝓜.v.frames := 𝓜.v.move_mem (𝓜.v.translate_mem m _) _
  have term (i n) : U (L i) n = ((U T n).translate (u i)).move (g i) := by
    simp only [U, L]
    rw [Model.flow_move _ (𝓜.v.translate_mem m _), Model.flow_translate _ m, f.frame_move (𝓜.v.translate_mem (mem m n) _), f.frame_translate (mem m n),
      Frame.map_move, Frame.map_translate]; rfl
  have limit (i) : B.ground.frame (L i) = ((B.ground.frame T).translate (u i)).move (g i) := by
    rw [B.ground.frame_move (𝓜.v.translate_mem m _), B.ground.frame_translate m]; rfl
  have edges (i) := diagonal m₀ (leaf i) ((root i).mono_right (Set.image_mono inside))
    ⟨𝓜.v.subset m₀, (le_min_iff.1 (small i).2.2).1.trans (lt.le.trans' (mod_cast Fintype.card_pos_iff.2 ⟨i⟩))⟩
    ⟨𝓜.v.subset (leaf i), (le_min_iff.1 (small i).2.2).2⟩
  simp only [term, limit] at edges
  have counts (e) := ((space m₀).inf (Ends.finset (fun i => Ends.move (g i) ⟨has (e * a i), rfl⟩) univ).1).tendsto (Ends.finset edges univ).2
  refine ⟨_, ⟨_, B.ground.mem m₀, g, by simpa using B.ground.width_eq m₀, ⟨fun i => (B.ground.sites_eq m₀).symm ▸ root i, apart.pairwise⟩, rfl⟩,
    Metric.isClosed_closedBall.mem_of_tendsto ((tendsto_finsetSum _ fun e _ => (counts e).div_const _).div_const _) ?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.comp top).eventually (h ι _ a u α lt fun i => (small i).imp_right And.left)] with n h
  convert h _ ⟨_, mem m n, rfl⟩ (width m n) _ ⟨U T₀ n, ⟨_, mem m₀ n, rfl⟩, g, width m₀ n,
    ⟨fun i => (sites m₀ n).symm ▸ (root i).mono_right (Set.image_mono (sub n)),
      fun _ _ ne => (apart.pairwise ne).mono (Set.image_mono (sub n)) (Set.image_mono (sub n))⟩, rfl⟩ using 1
  rw [div_right_comm, sum_div (a := _ ^ 2)]
  refine congrArg (· / 2) (sum_congr rfl fun e _ => ?_)
  rw [Picard.Wild.count, div_div, frame]
  refine congrArg₂ _ rfl ?_
  simp only [jets, Frame.move_unit, Frame.translate_unit, unit m n, unit m₀ n, Function.comp_apply, Divisor.area_smul, max_eq_left (Real.exp_pos _).le, mul_assoc]
  rw [mul_comm (Real.exp (s n) ^ 2)]

end SteinbergRankThree.Descent
