import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Countable.Conditions
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Countable.ProductCover

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Descent MeasureTheory RankTwoForms.Lift.Near.Dense

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {z η : ℝ}

theorem Dense.isBox_mirror {X} (h : Descent.IsBox S z η X) : Descent.IsBox S z η (S.mirror.sysMap X) := by
  obtain ⟨B, b, rfl⟩ := h
  have even {i : Fin 2} {X : Sys Ω} {D} (x : X.Over S.const ⊤) (h : (S.height i.rev).Even X D η η) : (S.height i).Even (S.mirror.sysMap X) D η η := by
    obtain ⟨N, A, rfl⟩ := X.exists_rep
    have n := (Sys.over_sys.1 x).1
    rw [SitedFieldEmbedding.sysMap_sys, Height.even_sys _ (S.const_mirror n) trivial]
    rw [Height.even_sys _ n trivial] at h
    have eq (X : Ω.Sub Unit) : S.side i (S.mirror X) = S.side i.rev X := by fin_cases i <;> simp [Presurface.side, S.mirror_mirror]
    rwa [S.height_apply, S.height_apply, eq, eq]
  exact ⟨fun i => S.mirror.sysMap (B i.rev),
    ⟨fun _ => by simpa using b.over _, fun _ => even (b.over _) (b.same _), fun n => even (b.over _) (b.other (by simpa))⟩, by simp [mul_comm]⟩

variable {𝓛 : Legs S j} {V : Set Lattices.Lat} {𝒟 : Set (SubspacePairCondition Ω)} {𝒵 : Set (Pad S)}

theorem Supplies.exists_pads (h : Supplies 𝓛 Vᶜ 𝒟 𝒵) (m : MeasurableSet V) : ∃ 𝒵' ⊆ 𝒵, 𝒵'.Countable ∧
    ∃ (N : ℕ → S.const.lin.Sub Unit) (A : ℕ → Ω.Sub Unit), (∀ n, On (zone 1) (N n) ∧ On (zone 1) (A n)) ∧
      ∀ e : Leg, ∀ z > 0, ∀ t, ∀ ε > 0, ∃ n κ, letI X := sys (S.const.incl (N n)) (A n)
        IsPad S t z ε X κ ∧ ∃ Z ∈ 𝒵', Z.Gives (turned S e (S.const.incl (N n))) (turned S e (A n)) (ε * X.rank)
          (e / 2 * X.rank * ((z + (2 - volume.real V + (1 + volume.real V) / e) / 2) ^ 2 + ε)) := by
  obtain ⟨P, o, late⟩ := S.exists_pad_list
  choose N A on on' eq using fun n => exists_zone (P n) 1
  obtain rfl := funext eq
  choose const _ pos using fun n => Sys.over_sys.1 (o n)
  have incl {X : Ω.Sub Unit} (c : S.const X) (o : On (zone 1) X) : On (zone 1) (S.const.toLin X) := S.const.incl.on_iff.1 (by rwa [S.const.incl_toLin c])
  let F (n) (y : Member × ℝ × ℝ) : Pad S := ⟨S.const.toLin (S.act y.1 (S.mirror (N n))), S.act y.1 (S.mirror (A n)), y.2.1, y.2.2,
    incl (by simp [const]) (by simp [on]), by simp [on']⟩
  have rank (n y) : (F n y).rank = exc (N n) (A n) := by simp [Pad.rank, F, const]
  obtain ⟨𝒵', sub, c, dense⟩ := exists_dense_below F 0 𝒵
  refine ⟨𝒵', sub, c, (S.const.toLin <| N ·), A, fun n => ⟨incl (const n) (on n), on' n⟩, fun e z z0 t ε ε0 => ?_⟩
  have e0 := e.pos
  obtain ⟨θ, θ0, lt⟩ := exists_between (lt_min ε0 (mul_pos e0 ε0))
  rw [lt_min_iff] at lt
  obtain ⟨η, η0, h⟩ := h.pads e 1 z0 θ0
  obtain ⟨n, κ, p⟩ := late z z0 t _ (lt_min ε0 η0)
  have box {δ} (l : min ε η ≤ δ) : Descent.IsBox S z δ (sys (N n) (A n)) := p.box.imp fun _ b => ⟨b.1.mono l l, b.2⟩
  simp only [S.const.incl_toLin (const _), Sys.rank_sys]
  refine ⟨n, κ, ⟨box (by simp), p.pos, fun q m x l => (p.hull q m x l).trans (by simp)⟩, ?_⟩
  set d := (2 - volume.real V + (1 + volume.real V) / e) / 2
  have near := dense n (.ofLegs e 1, e * (z + d) ^ 2 + θ, θ * exc (N n) (A n)) <|
    h _ _ (isBox_mirror (box (by simp))) (by simp [F, const]) (by rw [rank]) <| by
      have : e * (z + d) ^ 2 = (1 - volume.real V) * ((e * z + 1) * (z + 2)) + volume.real V * ((e * z + 2) * (z + 1)) +
          (volume.real V * (1 - volume.real V) + e * (2 - volume.real V - d) ^ 2) := by simp only [d]; field_simp; ring
      have l : 0 ≤ 1 - volume.real V := sub_nonneg.2 measureReal_le_one
      simp [F, probReal_compl_eq_one_sub m, this]
      positivity
  obtain ⟨y, ⟨m, -⟩, a, b⟩ := (near.and_eventually (q := fun y => y.2.2 + exc (S.act y.1 (S.mirror (A n))) (turned S e (A n)) < ε * exc (N n) (A n) ∧
      exc (turned S e (N n)) (S.act y.1 (S.mirror (N n))) + exc (N n) (A n) * y.2.1 / 2 < e / 2 * exc (N n) (A n) * ((z + d) ^ 2 + ε)) <| by
    refine .and ?_ ?_ <;> refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_ <;> simp <;> nlinarith [pos n]).exists
  exact ⟨_, m, a.le, by rw [rank]; simpa [F, const] using b.le⟩

theorem HasLift.hasDemands (h : HasLift 𝓛) : HasDemands 𝓛 := fun V m ⟨v0, v1⟩ => by
  obtain ⟨𝒟, 𝒵, h⟩ := h Vᶜ m.compl (by simp [probReal_compl_eq_one_sub m, v0, v1])
  obtain ⟨𝒵', sub, c, N, A, o, pads⟩ := h.exists_pads m
  obtain ⟨𝒟₁, s₁, c₁, h₁⟩ := exists_demands S 𝒟 m
  obtain ⟨𝒟₂, s₂, c₂, h₂⟩ := exists_demands S 𝒟 m.compl
  obtain ⟨𝒟₃, s₃, c₃, h₃⟩ := exists_demands S 𝒟 .univ
  refine ⟨𝒟₁ ∪ 𝒟₂ ∪ 𝒟₃, 𝒵', (c₁.union c₂).union c₃, c, fun s t a b => h.modules s t (a.trans (by simp [s₁, s₂, s₃])) (b.trans sub),
    fun e => ⟨fun {U α β} k ε ε0 => ?_, fun ε ε0 => Eventually.frequently ?_, ?_⟩⟩
  · filter_upwards [h.demands e 1 (half_pos ε0), eventually_gt_atTop 0] with a h a0
    filter_upwards [h, eventually_pos_and_pos] with p h p0
    have : 0 < a * ε ∧ 0 < e * a * ε := by constructor <;> positivity
    simp at k
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := k
    · exact h₁ a (e * a / 2) (Set.subset_union_left.trans Set.subset_union_left) a0 p0 ε0 (by linarith) (by rw [div_div_eq_mul_div]; linarith)
        fun q k r r' => h q (by simp [k, r, r'])
    · exact h₂ (a / 2) (e * a) (Set.subset_union_right.trans Set.subset_union_left) a0 p0 ε0 (by linarith) (by rw [div_inv_eq_mul]; linarith)
        fun q k r r' => h q (by simp [k, r, r'])
  · filter_upwards [h.demands e 1 (half_pos ε0), eventually_gt_atTop 0] with a h a0
    obtain ⟨δ, d, d1, le⟩ : ∃ δ > 0, δ ≤ 1 ∧ 3 * δ ≤ ε := ⟨min 1 (ε / 3), by positivity, by simp, by linarith [min_le_right 1 (ε / 3)]⟩
    obtain ⟨p, h, p0, B, b, eq⟩ := (h.and (eventually_pos_and_pos.and (Rectangles.eventually_exists_isBox_prod_eq S (fun _ => a0) d d1))).exists
    obtain ⟨A, A', o, o', x, x', q, m, -, -, -, g⟩ := h₃ (ℰ := 𝒟₃) (2 ^ ⌊a / p.1⌋₊) (2 ^ ⌊a / p.1⌋₊) le_rfl a0 p0 ε0 (lt_add_one _) (lt_add_one _)
      fun q k r r' => h q <| .inr <| .inr ⟨k, by
        have := And.intro congr(Sys.rank $k.fst) congr(Sys.rank $k.snd)
        simp [Points.blocksAt, excess_of_ge₂] at this
        simp [this, r, r']⟩
    refine ⟨_, A ⊔ A', ⟨B, b.mono le le, eq⟩, Class.sup _ (On.inl o) (On.inr o'), ?_, q, .inr m, by simpa using g⟩
    simpa [x, x', blocksOf, Points.blocks] using (sys_mul_of_disjoint (disjoint_zone 1 3) (Class.top _) o (Class.top _) o').symm
  · have := c.to_subtype
    have : Nonempty 𝒵' := let ⟨_, _, _, Z, m, _⟩ := pads e 1 one_pos ∅ 1 one_pos; ⟨Z, m⟩
    obtain ⟨f, onto⟩ := exists_surjective_nat (ℕ × 𝒵')
    refine ⟨fun n => N (f n).1, fun n => A (f n).1, _, _, fun n => ⟨(o _).1, (o _).2, _, (f n).2.2, le_rfl, le_rfl⟩, fun z z1 t ε ε0 => ?_⟩
    obtain ⟨k, κ, p, Z, m, g⟩ := pads e z (by linarith) t ε ε0
    obtain ⟨n, eq⟩ := onto (k, ⟨Z, m⟩)
    exact ⟨n, κ, by simp only [eq]; exact ⟨p, g⟩⟩

end RankTwoForms.Lift.Near
