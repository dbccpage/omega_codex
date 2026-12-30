import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits
import Gln.GaussianModel.SteinbergForms.Leaf.Contact

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Setting Roots)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L}

def Narrow {X : Type*} (l : Filter X) : Prop := ∃ (ι : Type) (s : ι → Set X), l = ⨅ i, 𝓟 (s i)

namespace Narrow
variable {X : Type*} {Y : Type} {l l' : Filter X}

theorem inf : Narrow l → Narrow l' → Narrow (l ⊓ l') | ⟨_, s, h⟩, ⟨_, t, k⟩ => ⟨_, Sum.elim s t, by simp [iInf_sum, h, k]⟩
theorem lift (f : Filter Y) (g : Set Y → Set X) : Narrow (f.lift' g) := ⟨f.sets, (g ·), iInf_subtype'⟩
theorem comap (f : X → Y) (l : Filter Y) : Narrow (l.comap f) := comap_eq_lift' (m := f) ▸ lift ..

theorem iInf {l : Y → Filter X} (h : ∀ j, Narrow (l j)) : Narrow (⨅ j, l j) := by
  choose ι s h using h
  exact ⟨Sigma ι, fun j => s j.1 j.2, by simp [iInf_sigma, ← h]⟩

theorem exists_tendsto {p : X → Prop} (h : ∃ᶠ x in l, p x) : Narrow l → ∃ (T : Type) (f : Filter T) (x : T → X), f.NeBot ∧ Tendsto x f l ∧ ∀ t, p (x t) := by
  classical
  rintro ⟨ι, s, rfl⟩
  choose x a b using fun t : Finset ι => (h.and_eventually (t.eventually_all.2 fun i _ => mem_iInf_of_mem i (mem_principal_self (s i)))).exists
  exact ⟨_, atTop, x, inferInstance, tendsto_iInf.2 fun i => tendsto_principal.2 ((eventually_ge_atTop {i}).mono fun t l => b t i (by simpa using l)), a⟩

end Narrow

theorem narrow_lists (v V) : Narrow (lists L v V) := .inf (.inf (.inf (.comap ..) (.iInf fun _ => .comap ..)) (.lift ..)) ⟨_, _, rfl⟩

def Common.Full (C : Common L) : Prop := ∀ R < 1, ∃ R' < 1, ∀ (v : Leaf.Vertex m) c,
  (∀ᶠ z in (v.over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), ‖(γ • z).entry‖ ≤ R) →
    ∃ᶠ X in lists L v {c}, X.unit = C.unit ∧ (∀ j, X.leaves j ⊆ C.leaves) ∧ ∀ j, ∀ z ∈ X.piece j, ‖z.entry‖ ≤ R'

theorem exists_common_unit (two : 2 ≤ m) {A : Set G} (s : A ⊆ L.window) (o : IsOpen A) (n : A.Nonempty) :
    ∃ C : Common L, C.unit = (L.exists_movable two).choose ∧ C.leaves = A ∧ C.Full := by
  obtain ⟨p, h⟩ := (L.exists_movable two).choose_spec
  obtain ⟨u, i, new⟩ := Site.exists_new (ℕ × ℕ) L.countable
  refine ⟨⟨two, ⟨fun k => L.sites ∪ u '' {j | j.1 < k}, fun _ _ l => union_subset_union_right _ (image_mono fun _ h => lt_of_lt_of_le h l)⟩,
    show L.sites ∪ _ = _ by simp,
    fun _ => L.countable.union ((to_countable _).image u), fun k => infinite_of_injective_forall_mem (i.comp (Prod.mk_right_injective k))
      (fun _ => show _ ∈ (L.sites ∪ _) \ (L.sites ∪ _) by simp [new, i.eq_iff]), _, p, A⟩, rfl, rfl, fun R l => (h A s o n R l).imp fun _ h => ⟨h.1, fun v c k => frequently_iff.2 ?_⟩⟩
  rintro _ ⟨_, ⟨a, x, b, y, rfl⟩, M, z, rfl⟩
  obtain ⟨t, y, l⟩ := (mem_lift'_sets (by exact fun _ _ l _ h j x m => l (h j x m))).1 y
  obtain ⟨⟨U, r⟩, ⟨u, p⟩, y⟩ := ((basis_sets _).prod Metric.nhds_basis_closedBall).mem_iff.1 y
  obtain ⟨D, z⟩ := (mem_iInf_of_directed (directed_of_isDirected_le fun _ _ l => principal_mono.2 fun _ h _ k => by exact h _ (l k)) _).1 z
  obtain ⟨X, ⟨mov, e, h⟩, x⟩ := ((h.2 v {c} (by simp) (by simpa using k) D D.2 U u r p).and_eventually x).exists
  exact ⟨X, ⟨⟨x, l fun j x m => y ⟨mem_smul_set_iff_inv_smul_mem.1 ((h j).1 m.1).2, by simpa [dist_eq_norm'] using ((h j).2 _ m.2).2⟩⟩, z mov⟩, e,
    fun j _ m => ((h j).1 m).1, fun j z m => ((h j).2 z m).1⟩

theorem exists_common (two : 2 ≤ m) {A : Set G} (s : A ⊆ L.window) (o : IsOpen A) (n : A.Nonempty) : ∃ C : Common L, C.leaves = A ∧ C.Full :=
  (exists_common_unit two s o n).imp fun _ => And.right

theorem Common.Full.exists_filter (F : C.Full) {c d : ℝ≥0} (p : 0 < c) (l : d < 1) : ∃ R : Norm m → ℝ, (∀ v, R v < 1) ∧ ∀ P : Outline,
    ‖P.area.centre‖₊ ∈ Icc c d → ∃ (T : Type) (f : Filter T) (N : T → Level C P), f.NeBot ∧ (∀ p, Level.Eventually C P p → ∀ᶠ t in f, p (N t)) ∧
      ∀ t v j, ∀ z ∈ ((N t).list v).piece j, ‖z.entry‖ ≤ R v := by
  choose R a h using fun v : Norm m => Leaf.Vertex.exists_bounded
    (fun k => ((Matrix.isUnit_transpose _).2 ((Group.isUnit v.1).map (Wall.mat k))).unit) (‖v.2‖ + 1) p l
  choose R' a k using fun v => F _ (a v)
  refine ⟨R', a, fun P b => ?_⟩
  choose T f X n t S using fun q v => (narrow_lists (L := L) _ _).exists_tendsto (k v (P.vertex v) (P.frameCircle q) (h v _ rfl (fun k j => by
    have := (norm_le_pi_norm _ j).trans (norm_le_pi_norm v.2 k)
    have := abs_sub_abs_le_abs_sub (P.round (v.2 k j) : ℝ) (v.2 k j)
    rw [Real.norm_eq_abs] at *; change |(P.round _ : ℝ)| ≤ _; linarith [P.round_near (v.2 k j), P.margin_lt_one]) (by
      rwa [max_eq_left (le_of_not_ge fun l => Stokes.log_ne_of_mem (P.mem_set (y := 0) (μ := 2 + q) |>.2 (by rwa [zero_sub, nnnorm_neg, ← P.depth_circle_eq_add]))
        (by positivity) (by simp))])))
  refine ⟨(Σ q, ∀ v, T q v) × ℕ, atTop.bind fun q => (Filter.pi (f q)).bind fun x => atTop.map (⟨q, x⟩, ·),
    fun x => ⟨x.1.1, fun v => X _ v (x.1.2 v), x.2, fun _ => (S ..).1, fun _ => (S ..).2.1⟩, ⟨fun e => ?_⟩,
    fun p h => eventually_bind.2 (h.mono fun q h => eventually_bind.2 ?_), fun _ _ => (S ..).2.2⟩
  · simpa only [eventually_bind, eventually_const] using eventually_false_iff_eq_bot.2 e
  · exact ((tendsto_piMap_pi (t q)).eventually h).mono fun _ h => eventually_map.2 (h.mono fun _ h => h ..)

theorem exists_outline {c : ℝ} (p : 0 < c) : ∃ t, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y : Roots ℂ_[ℓ], c ≤ ‖Roots.log y‖ →
    ∃ P : Outline, P.area.depth = t ∧ P.area.centre = y ∧ P.slack = ε ∧ ∀ x ∈ P.area.set 0, c / 2 ≤ ‖Roots.log x‖ := by
  obtain ⟨r, q, l⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c / 2, by positivity⟩) (half_pos p)
  obtain ⟨t, k⟩ := exists_rat_gt (max 0 (-Real.logb ℓ r))
  refine ⟨t, fun ε e y h => ?_⟩
  have H (x) (m : ‖x - y‖₊ ≤ Leaf.pw t) : c / 2 ≤ ‖Roots.log x‖ := by
    have : ‖Roots.log (x - y)‖ ≤ c / 2 := (Roots.nnnorm_log_le _).trans (le_of_not_ge fun n =>
      (m.trans_lt ((Leaf.powNeg_lt_powNeg_iff.2 (max_lt_iff.1 k).2).trans_eq (pw_neg_logb_of_pos (c := ⟨r, q.le⟩) q))).not_ge (l _ n))
    rw [map_sub, norm_sub_rev] at this; linarith [norm_sub_norm_le (Roots.log y) (Roots.log x)]
  have (x : ℝ) : ∃ r : ℚ, |r - x| ≤ ε ∧ ∀ q : ℚ, q = x → r = q := by
    obtain ⟨q, rfl⟩ | n := em (∃ q : ℚ, q = x)
    exacts [⟨q, by simp [e.1.le]⟩, (exists_rat_near x e.1).imp fun _ l => ⟨abs_sub_comm x _ ▸ l.le, fun q e => (n ⟨q, e⟩).elim⟩]
  choose f n rat using this
  exact ⟨⟨⟨y, t, ∅, mod_cast (max_lt_iff.1 k).1, _, half_pos p, fun x m _ => H x m⟩, rfl, ε, e.1, e.2, f, rat _ 0 (by simp), n,
    fun q => rat _ q rfl⟩, rfl, rfl, rfl, fun x m => H x (by simpa using m.1)⟩

theorem Common.Full.exists_levels (F : C.Full) {y : O → Roots ℂ_[ℓ]} {ε : O → ℝ} {c d : ℝ≥0} (p : 0 < c) (l : d < 1) (e : ∀ o, ε o ∈ Ioo 0 1)
    (h : ∀ o, c ≤ ‖Roots.log (y o)‖₊ ∧ ‖y o‖₊ ∈ Icc c d) : ∃ (S : Type) (𝒮 : Ultrafilter S), ∀ {I} {𝒰 : Ultrafilter I} (out : I → O) (inn : I → S),
      (∀ p : O → S → Prop, (∀ o, ∀ᶠ s in 𝒮, p o s) → ∀ᶠ i in 𝒰, p (out i) (inn i)) → Tendsto (ε ∘ out) 𝒰 (𝓝 0) →
        ∃ Z : Levels C 𝒰 out, (∃ t, ∀ o, (Z.outline o).area.depth = t) ∧ (∀ o, (Z.outline o).area.centre = y o) ∧ ∀ o, (Z.outline o).slack = ε o := by
  choose P dp a b off using fun o => (exists_outline (c := c) p).choose_spec _ (e o) _ (h o).1
  obtain ⟨R, r, k⟩ := F.exists_filter p l
  choose _ f N n k B using fun o => k (P o) (a o ▸ (h o).2)
  obtain ⟨𝒮, s⟩ := Ultrafilter.exists_le (Filter.pi f)
  refine ⟨_, 𝒮, fun {I 𝒰} out inn H t => ?_⟩
  replace H (p : ∀ o, Level C (P o) → Prop) (h : ∀ o, Level.Eventually C _ (p o)) :=
    H (fun o s => p o (N o (s o))) fun o => s ((tendsto_eval_pi f o).eventually (k o _ (h o)))
  obtain ⟨x, m, T⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => ‖y (out i)‖₊) (tendsto_principal.2 (.of_forall fun i => (h _).2))
  have q : (0 : ℝ) < x := p.trans_le m.1
  exact ⟨⟨P, fun i => N _ (inn i _), H _, by simpa only [b] using! t, -(1 - (ℓ : ℝ)⁻¹) * Real.logb ℓ x,
    mul_pos_of_neg_of_neg (by simp [Leaf.ell_inv_lt]) (Real.logb_neg one_lt q (m.2.trans_lt l)),
    by simpa only [a] using! ((NNReal.tendsto_coe.2 T).logb q.ne').const_mul _, ⟨_, half_pos (NNReal.coe_pos.2 p), .of_forall fun _ => off _⟩,
    fun v => ⟨_, r v, .of_forall fun _ => B _ _ v⟩⟩, ⟨_, dp⟩, a, b⟩

omit [AdicField σ K] in
theorem exists_off {𝒦} {P : Sheets.Power K 𝒦} (F : Sheets.Fibre P) :
    ∃ c > 0, ∃ d < 1, ∀ᶠ i in uiter 𝒦 P.inner, c ≤ ‖Roots.log (F.pt i)‖₊ ∧ ‖F.pt i‖₊ ∈ Icc c d := by
  obtain ⟨r, p, s⟩ := F.spread
  replace s (x) : ∀ᶠ i in uiter 𝒦 P.inner, r ≤ ‖F.pt i - x‖ := eventually_uiter.2 (.of_forall (s · x))
  have l : √(ℓ : ℝ)⁻¹ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using Leaf.ell_inv_lt)
  have b (i) := Real.le_sqrt_of_sq_le (F.small i)
  suffices ∃ c > 0, ∀ᶠ i in uiter 𝒦 P.inner, c ≤ ‖Roots.log (F.pt i)‖₊ from let ⟨c, q, h⟩ := this
    ⟨min c ⟨r, p.le⟩, lt_min q p, ⟨_, Real.sqrt_nonneg _⟩, l, by
      filter_upwards [h, s 0] with i h s using ⟨min_le_of_left_le h, min_le_of_right_le (sub_zero (F.pt i) ▸ s :), b i⟩⟩
  obtain ⟨⟨c, q, h⟩, B, -, k⟩ := And.intro (Roots.exists_le_height Cl p) (Roots.exists_height_le Cl l)
  refine ⟨_, half_pos q, ?_⟩
  choose x e n using fun i => Roots.exists_height_eq (Roots.log (F.pt i))
  choose a z using fun i => (Roots.log_eq_zero (x := F.pt i - x i)).1 (by simp [e])
  have u := Roots.height_unity_pos (K := Cl)
  obtain ⟨t, -, T⟩ := (isCompact_closedBall 0 (B / (Roots.unity : Roots Cl).height : ℝ≥0)).ultrafilter_le_nhds ((uiter 𝒦 P.inner).map a) <|
    tendsto_principal.2 <| .of_forall fun i => mem_closedBall_zero_iff.2 <| show ‖a i‖₊ ≤ B / _ from (le_div_iff₀ u).2 <| by
      rw [← Roots.height_smul, ← z]; exact Roots.height_sub_le (k _ (b i)) ((n i).trans_le ((Roots.nnnorm_log_le _).trans (k _ (b i))))
  filter_upwards [s (t • Roots.unity), T (Metric.closedBall_mem_nhds t (NNReal.coe_pos.2 (div_pos (half_pos q) u)))] with i s T
  refine le_of_not_ge fun l => (half_lt_self q).not_ge ((h _ s).trans ?_)
  rw [show F.pt i - t • Roots.unity = x i + (a i - t) • Roots.unity by rw [sub_smul, ← z]; abel]
  exact Roots.height_add_le ((n i).trans_le l) (by rw [Roots.height_smul]; exact (le_div_iff₀ u).1 (mem_closedBall_iff_norm.1 T))

end SteinbergForms.Filling.Limit
