import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.DeepLevels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Filtration

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {J H ℒ 𝔎 ι : Type} [Group H] [Group 𝔎] [Fintype J] [LinearOrder J]
  [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} {C₀ : ℝ}

theorem exists_lebesgue {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {Z : Set T} (compact : IsCompact Z) {P : Set T → Prop} (h : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, P U) :
    ∃ V ∈ 𝓝 (1 : T), ∀ x ∈ Z, ∃ U, P U ∧ ∀ a ∈ V, ∀ b ∈ V, x * (a * b) ∈ U := by
  refine compact.induction_on ⟨.univ, by simp⟩ (fun _ _ l => Exists.imp fun _ h => ⟨h.1, fun x m => h.2 x (l m)⟩) (fun _ _ ⟨V, a, b⟩ ⟨V', a', b'⟩ => ⟨_, inter_mem a a', fun x m => ?_⟩) fun x m => ?_
  · obtain m | m := m
    exacts [(b x m).imp fun _ h => ⟨h.1, fun _ x _ y => h.2 _ x.1 _ y.1⟩, (b' x m).imp fun _ h => ⟨h.1, fun _ x _ y => h.2 _ x.2 _ y.2⟩]
  obtain ⟨U, nhds, p⟩ := h x m
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (x, 1) x (mul_one x) nhds)
  obtain ⟨V, v, split⟩ := exists_nhds_one_split b
  exact ⟨A, mem_nhdsWithin_of_mem_nhds a, V, v, fun y m => ⟨U, p, fun a x b z => sub (a := (y, a * b)) ⟨m, split a x b z⟩⟩⟩

section
variable {S : Square L n} (act : 𝓒.Action S H) (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) {𝔪 : J → Gens S.R} {D₀ : ℝ × ℝ}

theorem isLocal_near' (U δ ε E) : act.levels.IsLocal (𝓒.near' S U δ ε E) where
  subset _ := Set.image_subset_iff.2 fun _ h => move_mem' _ (move_mem' _ (move_mem' _ h.2.1))
  mono _ _ le := Set.image_mono fun _ h => ⟨h.1, h.2.1, h.2.2.subset (𝓒.box_mono (𝓒.anti le) subset_rfl)⟩
  stable := by rintro y l c m _ ⟨_, ⟨f, h, rfl⟩, rfl⟩; exact ⟨(f.1, act.act (onSide y c) f.2), ⟨h.1, act.mem _ h.2.1, act.stable y m h.2.2⟩, by simp [Cells.Action.levels, ev, od, act.move]⟩

theorem isLocal_one : act.levels.IsLocal fun _ => {(0, 1)} := ⟨fun _ => Set.singleton_subset_iff.2 S.one_mem, monotone_const, by simp [Gens.map]⟩

theorem off_one : ∀ p ∈ ({(0, 1)} : Gens S.R), Lies (Set.range spare)ᶜ p.2 ∧ p.1 ≤ 0 := by rintro _ rfl; exact ⟨.of_fixed smul_one, le_rfl⟩

theorem off_near' (U δ ε E l) : ∀ p ∈ 𝓒.near' S U δ ε E l, Lies (Set.range spare)ᶜ p.2 ∧ p.1 ≤ E := Set.forall_mem_image.2 fun p m =>
  ⟨(lies_move odd (lies_move odd (Variety.lies_ev p.2))).mono (by rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩; simp [spare]), m.1.2⟩

theorem exists_copies [Fintype ι] (alg : IsAlgebra S.sec) {𝔞 𝔟 F : Gens S.R} (comm : ∀ p ∈ 𝔞 ∪ 𝔟, ∀ s, Commute (od (od s)) p.2) {A U δ ε E l} {d : ι → ℝ × ℝ} {β : ι → S.R}
    (near : ∀ i, d i ∈ Set.Icc 0 E ∧ β i ∈ S.sec (d i) ∧ S.Nearly (𝓒.box (𝓒.cell l) U) δ ε (β i)) (sub : F ⊆ 𝓒.near' S U δ ε E l) (fin : F.Finite) :
    ∃ b ⊆ 𝓒.near' S U δ ε E l, b.encard ≤ Fintype.card ι ∧ ∀ D, S.space₂.excess (𝔞.mul (.range fun i => (d i, od (od (od (β i)))))) (𝔞.mul F ∪ (𝔟 ∪ S.rels A)) D ≤
      S.space₂.excess (𝔞.mul b) (𝔞.mul F ∪ (𝔟 ∪ S.rels A)) D := by
  have := fin.fintype
  choose f _ ef using fun p : F => sub p.2
  obtain ⟨g, apart⟩ := exists_apart_copy β (f · |>.2)
  have each {α : Type} [Finite α] (J) (x : α → S.R) (i) : move J x i = move J (x i) := map_move J (fun x : α → S.R => x i) (fun _ _ => rfl) x
  obtain ⟨a, ea⟩ := exists_move_eq odd β; obtain ⟨b, eb⟩ := exists_move_eq even (g • β)
  replace eb : (b * g * a⁻¹) • move odd β = move even (g • β) := by simp [ea, eb, mul_smul]
  obtain ⟨Z, x, y⟩ := apart.symm
  obtain ⟨c, fix, moves⟩ := ((lies_move even (Nominal.lies (f · |>.2))).apart (lies_move odd (Nominal.lies β)) (by simpa using Variety.disjoint_halves)).exists_glue (g := 1)
    (h := b * g * a⁻¹) (by rw [one_smul, eb]; exact (lies_move _ x).apart (lies_move _ y) ((Set.disjoint_image_iff even.injective).2 disjoint_compl_right))
  obtain ⟨z, enum⟩ := Set.countable_iff_exists_subset_range.1 ((Set.countable_range fun p => ev (f p).2).union (Set.countable_range fun i => od (β i)))
  obtain ⟨θ, m, m', swap⟩ := alg.swaps c z
  replace swap (s) (m : s ∈ _ ∪ _) : SemiconjBy (od (od θ⁻¹.1)) (od (od (c • s))) (od (od s)) := let ⟨k, e⟩ := enum m; e ▸ ((SemiconjBy.units_inv_symm_left (swap k)).map od).map od
  replace m : od (od θ.1) ∈ S.sec 0 := move_mem' _ (move_mem' _ m); replace m' : od (od θ⁻¹.1) ∈ S.sec 0 := move_mem' _ (move_mem' _ m')
  have new (i) := swap _ (.inr ⟨i, rfl⟩); have old (p) := swap _ (.inl ⟨p, rfl⟩)
  simp only [show ∀ i, c • od (β i) = ev (g • β i) from fun i => by simpa only [Pi.smul_apply, each] using! congrFun (moves.trans eb) i] at new
  simp only [show ∀ p, c • ev (f p).2 = ev (f p).2 from fun p => by simpa only [Pi.smul_apply, each] using! congrFun (fix.trans (one_smul ..)) p] at old
  refine ⟨.range fun i => (d i, od (od (ev (g • β i)))), Set.range_subset_iff.2 fun i => ⟨(d i, g • β i), ⟨(near i).1, S.copy_mem g (near i).2.1, (near i).2.2.copy g⟩, rfl⟩,
    (congrArg _ Set.image_univ.symm).trans_le ((Set.encard_image_le ..).trans (by simp)), fun D => le_trans (S.G.mono ?_ ?_) (S.G.map_le (S.act (od (od θ⁻¹.1))) ..)⟩
  · refine S.space₂.ideal_le_iff.2 (Set.forall_mem_image2.2 fun p k => Set.forall_mem_range.2 fun i ξ x =>
      ⟨_, S.space₂.smul_mem_ideal (Set.mem_image2_of_mem k ⟨i, rfl⟩) (ξ := od (od θ.1) • ξ) (by simpa using S.smul_mem m x), ?_⟩)
    change od (od θ⁻¹.1) • (p.2 * od (od (ev (g • β i)))) • od (od θ.1) • ξ = (p.2 * od (od (od (β i)))) • ξ
    simp only [← mul_smul]; rw [← mul_assoc, (SemiconjBy.mul_right (comm p (.inl k) _) (new i)).eq, mul_assoc, ← map_mul, ← map_mul]; simp
  refine Submodule.map_le_iff_le_comap.2 (S.space₂.ideal_le_iff.2 fun p k ξ x => ?_)
  change od (od θ⁻¹.1) • p.2 • ξ ∈ S.space₂.ideal S.Γ (𝔞.mul F ∪ (𝔟 ∪ S.rels A)) D
  rw [← mul_smul]
  have easy (h : Commute (od (od θ⁻¹.1)) p.2) : (od (od θ⁻¹.1) * p.2) • ξ ∈ S.space₂.ideal S.Γ (𝔞.mul F ∪ (𝔟 ∪ S.rels A)) D := by
    rw [h.eq, mul_smul]; exact S.space₂.smul_mem_ideal k (by simpa using S.smul_mem m' x)
  obtain ⟨p, a, q, b, rfl⟩ | k | k := k
  · exact easy ((comm p (.inl a) _).mul_right ((congrArg (fun q : (ℝ × ℝ) × S.R => Commute (od (od θ⁻¹.1)) q.2) (ef ⟨q, b⟩)).mp (old ⟨q, b⟩)))
  · exact easy (comm p (.inr k) _)
  · exact S.space₂.smul_mem_ideal (p := (0 + p.1, _)) (.inr (.inr (mul_mem_rels m' k))) (by rwa [zero_add])

variable (chain : act.levels.IsChain 𝔪 D₀)
include pure small chain

theorem isLocal_rel (j) : act.levels.IsLocal fun l => .after 𝔪 j ∪ S.rels (𝓒.set l) :=
  .union ⟨fun l => Set.iUnion₂_subset fun i _ => (chain.isLocal i).subset l, monotone_const, fun y _ _ k =>
    (Set.image_iUnion₂ ..).trans_subset (Set.iUnion₂_mono fun i _ => (chain.isLocal i).stable y k)⟩ (act.isRing pure small 0).1

omit pure small in
theorem sum_layers (A D) : ∑ j, S.space₂.excess (𝔪 j) (.after 𝔪 j ∪ S.rels A) D = S.colength A D := by
  rw [S.space₂.sum_excess, Space₂.excess, S.space₂.ideal_one (Set.iUnion_subset fun j => (chain.isLocal j).subset ⊥) chain.one, colength_eq]

theorem cost_exists_layer_length_bound [IsDirectedOrder ℒ] {D} {r r' x : ℝ} (pr : 0 ≤ r) (lt : r < r') (px : 0 < x) (total : ∀ l, 𝓒.index l * S.colength (𝓒.set l) D ≤ .ofReal (r * x)) :
    ∃ (c : J → ℝ) (l₁ : ℒ), ∑ j, c j ≤ r' ∧ ∀ j, 0 < c j ∧ ∀ l ≥ l₁, 𝓒.index l * S.space₂.excess (𝔪 j) (.after 𝔪 j ∪ S.rels (𝓒.set l)) D ≤ .ofReal (c j * x) := by
  obtain ⟨δ, pδ, tiny⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card J)
  let u (F : Gens S.R) (j l) := 𝓒.index l * S.space₂.excess (.after 𝔪 j ∪ S.rels (𝓒.set l) ∪ (𝔪 j).mul F) (S.rels (𝓒.set l)) D
  let e (j l) := 𝓒.index l * S.space₂.excess (𝔪 j) (.after 𝔪 j ∪ S.rels (𝓒.set l)) D
  have mono {F} (f : F ⊆ all S.sec) (fix : ∀ φ, F.map φ = F) (j) : Monotone (u F j) := fun l l' le => by
    obtain ⟨c, h⟩ := (Levels.refine (J := Unit) (act.isRing pure small D) (fun _ => chain.isLocal j) (fun _ => isLocal_rel act pure small chain j) (fun _ _ => Set.subset_union_right) le (fun _ => f) true).1
    simpa only [fix, Fintype.sum_unique] using! h
  have add (j l) : u {(0, 1)} j l = u ∅ j l + e j l := by
    simp only [u, e, ← mul_add, Gens.mul_one, show (𝔪 j).mul ∅ = ∅ from Set.image2_empty_right, Set.union_empty]
    rw [S.space₂.excess_union, Set.union_assoc, Set.union_self]
  have fin (j l) : u {(0, 1)} j l ≤ .ofReal (r * x) := (mul_le_mul_right ((S.G.mono_left (S.space₂.isSub_Γ.ideal_le (Set.union_subset ((isLocal_rel act pure small chain j).subset l)
    ((Gens.mul_one _).trans_subset ((chain.isLocal j).subset l))))).trans colength_eq.ge) _).trans (total l)
  have ne (j l) := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((add j l).ge.trans (fin j l)))
  obtain ⟨l₁, near⟩ := (eventually_all.2 fun j => ((tendsto_atTop_iSup (mono (F := {(0, 1)}) (Set.singleton_subset_iff.2 S.one_mem) (by simp [Gens.map]) j)).add_const
    (.ofReal (δ * x))).eventually_const_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (fin j))) (by positivity))).exists
  refine ⟨fun j => (e j l₁).toReal / x + δ, l₁, ?_, fun j => ⟨by positivity, fun l le => ENNReal.le_of_add_le_add_left (ne j l).1 ?_⟩⟩
  · have := ENNReal.toReal_le_of_le_ofReal (by positivity) (total l₁)
    rw [← sum_layers act chain, Finset.mul_sum, ENNReal.toReal_sum fun j _ => (ne j l₁).2, ← div_le_iff₀ px, Finset.sum_div] at this
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; linarith
  · rw [add_mul, div_mul_cancel₀ _ px.ne', ENNReal.ofReal_add (by simp) (by positivity), ENNReal.ofReal_toReal (ne j l₁).2, ← add_assoc]
    exact (add j l).ge.trans ((le_iSup _ l).trans ((near j).trans (add_le_add_left ((add j l₁).trans_le (add_le_add_left (mono (Set.empty_subset _) (by simp [Gens.map]) j le) _)) _)))

end

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 400000

theorem stays_near' (U δ ε E l) : Stays (𝓒.near' 𝕊 U δ ε E l) := by
  rintro _ ⟨⟨D, f⟩, m, rfl⟩
  dsimp only [ev, od, moveHom_apply]
  filter_upwards [speed_mem (f := f) (D := D) m.2.1, nearly_speed (f := f) m.2.2 D, speed_move even D f, speed_move odd D (move even f), speed_move odd D (move odd (move even f))] with j a b c d e
  rw [e, d, c]; exact ⟨(D, speed j D f), ⟨m.1, a, b⟩, rfl⟩

def IsMade (𝔞 : Gens (𝕊).R) : Prop := Stays 𝔞 ∧ ∀ p ∈ 𝔞, Lies (Set.range fun s => odd (odd s))ᶜ p.2

variable (Q mem) in
theorem builds : (𝕊).Builds IsMade where
  one := ⟨stays_one, by rintro _ ⟨_, rfl, rfl⟩; exact .of_fixed smul_one⟩
  even U θ D := ⟨stays_eqns even U θ D, by rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩; exact lies_ev f (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)⟩
  odd U θ D := ⟨by simpa only [ev, od, moveHom_apply, Variety.move_move'] using stays_eqns (Q := Q) (mem := mem) (even.trans odd) U θ D, by
    rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩; exact (lies_move odd (Variety.lies_ev f)).mono (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; simp)⟩
  mul h k := ⟨h.1.mul k.1, Set.forall_mem_image2.2 fun p a q b => lies_times (h.2 p a) (k.2 q b)⟩

theorem IsMade.off {𝔞 : Gens (𝕊).R} (h : IsMade 𝔞) (p) (m : p ∈ 𝔞) : Lies (Set.range spare)ᶜ p.2 :=
  (h.2 p m).mono (Set.compl_subset_compl.2 (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩))

theorem IsMade.comm {𝔞 : Gens (𝕊).R} (h : IsMade 𝔞) (p) (m : p ∈ 𝔞) (s : (𝕊).R) : Commute (od (od s)) p.2 :=
  ((lies_move odd (Variety.lies_range_odd_oddEmbedding s)).apart (h.2 p m) (by rw [← Set.range_comp]; exact disjoint_compl_right)).comm

variable (act : 𝓒.Action (Q.square mem) H) (pure : (Q.square mem).IsPure) (small : 𝓒.IsSmall (Q.square mem) C₀) {𝔪 : J → Gens (Q.square mem).R} {D₀ E : ℝ × ℝ}
  (chain : act.levels.IsChain 𝔪 D₀) (made : ∀ j, IsMade (𝔪 j))
include chain made

theorem solid_rel (j A) : IsSolid (.after 𝔪 j ∪ (𝕊).rels A) :=
  ((spans_of (Set.iUnion₂_subset fun i _ => (chain.isLocal i).subset ⊥) fun p m => let ⟨i, _, m⟩ := Set.mem_iUnion₂.1 m; (made i).off p m).union (spans_rels A)).solid <|
    .union (fun p m => let ⟨i, l, m⟩ := Set.mem_iUnion₂.1 m; ((made i).1 p m).mono fun _ => Set.mem_biUnion l) (stays_rels A)

include pure small

theorem isLayer (a : DirectImageDegrees Q mem) {w : ℚ} (le : cond a.y (D₀ + E).2 (D₀ + E).1 ≤ w) {𝒦} (loc : act.levels.IsLocal 𝒦) (stays : ∀ l, Stays (𝒦 l))
    (off : ∀ l, ∀ p ∈ 𝒦 l, Lies (Set.range spare)ᶜ p.2 ∧ p.1 ≤ E) (j) : IsLayer act a w (𝔪 j) (fun l => .after 𝔪 j ∪ (𝕊).rels (𝓒.set l)) 𝒦 :=
  ⟨chain.isLocal j, isLocal_rel act pure small chain j, loc, fun _ => Set.subset_union_right, (spans_of ((chain.isLocal j).subset ⊥) (made j).off).solid (made j).1, (made j).1,
    fun _ => solid_rel act chain made .., stays, fun l => Set.forall_mem_image2.2 fun p x q y => ⟨lies_times ((made j).off p x) (off l q y).1, le_trans (by
      have := add_le_add (chain.deg j p x).2 (off l q y).2; cases a.y; exacts [this.1, this.2]) le⟩⟩

theorem isLayer_one (a : DirectImageDegrees Q mem) {w : ℚ} (le : cond a.y D₀.2 D₀.1 ≤ w) (j) : IsLayer act a w (𝔪 j) (fun l => .after 𝔪 j ∪ (𝕊).rels (𝓒.set l)) fun _ => {(0, 1)} :=
  isLayer act pure small chain made a (E := 0) (by rwa [add_zero]) (isLocal_one act)
    (fun _ => by simpa only [Gens.at, Set.image_singleton] using stays_one (Q := Q) (mem := mem)) (fun _ => off_one) j

theorem isLayer_near (a : DirectImageDegrees Q mem) {w : ℚ} (le : cond a.y (D₀ + E).2 (D₀ + E).1 ≤ w) (U δ ε j) :
    IsLayer act a w (𝔪 j) (fun l => .after 𝔪 j ∪ (𝕊).rels (𝓒.set l)) (𝓒.near' 𝕊 U δ ε E) :=
  isLayer act pure small chain made a le (isLocal_near' act U δ ε E) (stays_near' U δ ε E) (off_near' U δ ε E) j

end FormsAsCovers.Blur.ModuleRanks.Layer
