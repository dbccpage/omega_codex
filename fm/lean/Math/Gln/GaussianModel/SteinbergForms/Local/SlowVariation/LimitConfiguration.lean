import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SubmoduleLimits
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.LengthInequalities

noncomputable section
namespace SteinbergForms.Filling.Chow.Marked
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local Local.Lengths Theta
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {G H Δ A I α : Type} [Group G] [Group H] [TopologicalSpace H] [Group Δ]
  {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} [Finite α] {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} [IsScaled V] {η η₀ κ β k r ε : ℝ}

theorem exists_saturation {b : I → Bop K} {S : Set Site} (c : S.Countable) (lim : Limited 𝒱 b) (int : ∀ m, ‖b m‖ ≤ 1) (off : ∀ m, (b m).On Sᶜ) :
    ∃ (π : I → Bop K) (_ : HasLim (K := fun _ => K) fun m => (π m).val.range), (∀ m, Bop.IsProj (π m) ∧ (π m).On Sᶜ) ∧
      (V.lim fun m => (π m).val.range) = (limitBoundedOperator V b).val.range ∧ ∀ ε > 0, ∀ᶠ θ in atTop, ∀ᶠ m in 𝒱, len (π m).lattice ((b m).lattice ⊔ ball θ) ≤ ε * θ := by
  obtain ⟨Z, hZ, o, -, -, e⟩ := V.exists_lim_between_off (A := fun _ => ⊥) (B := fun _ => ⊤) c (on_range (on_limitBoundedOperator V (.of_forall off))) (fun _ => Class.bot _)
    (fun _ => Class.top _) (by simp) (by simp) (by simp)
  obtain ⟨π, lπ, proj⟩ := exists_projs (𝒱 := 𝒱) c Z o
  obtain rfl := funext fun m => (proj m).2.2
  refine ⟨π, hZ, fun m => ⟨(proj m).1, (proj m).2.1⟩, e, fun ε z => ?_⟩
  have le : (limitBoundedOperator V π).lattice ≤ lat (span (limitBoundedOperator V b).lattice) := by
    refine le_lat_iff.2 ⟨?_, Bop.norm_le_one_iff.1 (norm_limitBoundedOperator_le V (.of_forall fun m => by simpa using (proj m).1.deep))⟩
    have := lπ.tame.sites
    have l := V.lim_mono (X := fun m => (π m).val.graph) (Y := fun m => (π m).val.range.comap .snd)
      (.of_forall fun m => by rw [← Lin.Sub.map_le_iff]; simp [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage])
    rw [(lπ.tends V).lim, V.lim_comap_snd, e, ← Lin.Sub.map_le_iff] at l
    rw [Bop.span_lattice, Bop.span_lattice]
    exact le_trans (by simp [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage]) l
  have eq {K : Lin} [Tensor K] [ValuedField K] (a b : Bop K) (θ) : len a.lattice (b.lattice ⊔ ball θ) = len (a.lattice ⊔ b.lattice) (ball θ) - len b.lattice (ball θ) := by
    have x := a.lattice_within; have y := b.lattice_within
    rw [len_sup_eq a.lattice _ _, add_sub_cancel_right]
  filter_upwards [(RankTwoForms.Leaf.JetValueComparison.tendsto_saturate (Bop.norm_le_one_iff.1 (norm_limitBoundedOperator_le V (.of_forall int)))).eventually_lt_const z, eventually_gt_atTop 0] with θ h t
  replace h := (len_mono_left le _).trans_lt ((div_lt_iff₀ t).1 h)
  simp only [eq] at h ⊢
  exact ((((lπ.tends V).spans.sup (lim.tends V).spans).tendsto_len θ).sub (tendsto_len_limitBoundedOperator V θ lim)).eventually_le_const h

variable [AdicField σ K] (p : Marked K A α) {𝒮 : Sections σ A toH mat} {x : Family V.K A} [NeZero n] {ι : G →* H} {h : H} {b : GL (Fin n) ℚ_[ℓ]}

set_option maxHeartbeats 600000 in
theorem nearly_fills {y : I → G × Shtuka Cl n} {a : I → Bop K}
    (conv : 𝒮.Converges V (fun m => ι (y m).1 * h) (fun m => tube ((y m).2.translate b) r) x) (cheap : (p.problem 𝒮 ι h b r η₀).AddsSmallColength 𝒱 k κ β y a)
    (lim : Limited 𝒱 a) (new : ∀ m, p.marks.new * a m = a m ∧ ‖a m‖ ≤ 1 ∧ (a m).On (range p.u)ᶜ) (lt : η₀ < η) (k0 : 0 < k) (j) :
    letI X := (limitBoundedOperator V (p.marks.v j * p.marks.w 1 * a ·)).val.range
    (p.config x η).countIn (p.mark V) ⊥ + (p.config x η).mass * rk X - (p.config x η).countIn (p.mark V) X ≤
      β + (k + 1) * (κ - (1 - (p.config x η).countIn (p.mark V) ⊥) / 2) := by
  have off (i) := (p.marks.on_copies i).imp (·.mono p.marks.disjoint.subset_compl_left) (·.mono p.marks.disjoint.subset_compl_left)
  have nv : ‖p.marks.v j‖ ≤ 1 := by simpa using p.marks.copies.deep_v j
  have nw : ‖p.marks.w 1‖ ≤ 1 := by simpa using p.marks.copies.deep_w 1
  obtain ⟨π, _, proj, e, sat⟩ := exists_saturation (V := V) (b := (p.marks.v j * p.marks.w 1 * a ·)) (countable_range p.u) (by fun_prop)
    (fun m => mul_int (mul_int nv nw) (new m).2.1) fun m => ((off j).1.mul (off 1).2).mul (new m).2.2
  obtain ⟨C, s, int, on, inst, mass, count⟩ := p.exists_ops conv
  obtain ⟨F, cheap⟩ := cheap (7 * C)
  rw [← e]
  refine le_of_forall_pos_le_add fun δ d0 => ?_
  obtain ⟨ε, z, rfl⟩ : ∃ ε > 0, δ = (k + 11) / 2 * ε := ⟨2 * δ / (k + 11), by positivity, by field_simp⟩
  have bot := count η (fun _ => ⊥) fun _ => Class.bot _
  obtain ⟨θ, b₂, mark, mass, sat, t, big⟩ := (((tendsto_id.const_mul_atTop k0).eventually (bot.ge ε z)).and <|
    ((count η (fun m => (π m).val.range) fun m => on_range (proj m).2).ge ε z).and <| ((mass η).ge ε z).and <| (sat ε z).and <| (eventually_gt_atTop 0).and <|
      (tendsto_id.const_mul_atTop z).eventually_ge_atTop F).exists
  obtain ⟨D, d₁, d₂⟩ := ((eventually_ge_atTop (2 * ((k + 1) * θ))).and ((tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop (4 * ((k + 1) * θ)))).exists
  obtain ⟨m, b₁, b₂, mark, mass, sat, inst, cheap, rank⟩ := ((bot.le ε z θ t).and <| b₂.and <| mark.and <| mass.and <| sat.and <| (inst D η).and <| (cheap θ t).and <|
    ((V.tendsto_rk fun m => (π m).val.range).const_mul (p.config x η).mass).eventually_const_le (sub_lt_self _ z)).exists
  replace cheap := cheap _ ⟨D, η, d₁, d₂, instances_mono inst (by linarith) le_rfl⟩
  have i (j) := int m (p.lowered η j); have o (j) := on m (p.lowered η j)
  have key := p.marks.len_jets i o (proj m).1 (proj m).2 θ
  have u := p.marks.cost_latticeLength_sup_eq_half_add_len_jets i o (N := (p.marks.w 1 * a m).lattice) (by
    rw [Marks.w, ← p.marks.copies.mul_w, mul_assoc]; exact Bop.lattice_mul_le _ (mul_int nw (new m).2.1)) θ
  rw [← Bop.lattice_mul, ← mul_assoc, ← Marks.new, (new m).1] at u
  simp only [Problem.old, problem, u, p.marks.cost_latticeLength_compl_eq_half i o] at cheap
  simp only [id, V.lim_bot] at b₁ b₂ big
  have wi (a : Bop K) := p.marks.within_jets i θ a.lattice_within
  have split := len_triangle (π m).lattice ((p.marks.v j * p.marks.w 1 * a m).lattice ⊔ ball θ) _ ((π m).lattice_within.trans (by within))
    (p.marks.within_jets i θ (by have := (p.marks.v j * p.marks.w 1 * a m).lattice_within; within))
  have move := len_mono_right (p.marks.w 1 * a m).lattice (act_le_iff.1 ((p.marks.on_copies j).1.act_le (p.marks.lies_jets o θ).2.2 nv)) (wi _)
  replace move := (len_image (p.marks.v j) (p.marks.w 1 * a m).lattice (p.marks.jets (fun j => s m (p.lowered η j)) θ) (by rw [← Bop.lattice_mul]; exact wi _)).trans_le move
  rw [← Bop.lattice_mul, ← mul_assoc] at move
  have deep : ball θ ≤ p.marks.jets (fun j => s m (p.lowered η j)) θ := by rw [Marks.jets]; exact le_sup_of_le_right (Bop.ball_le_preact (i none) θ)
  rw [len_sup_of_le deep] at split
  refine le_of_mul_le_mul_right ?_ t
  rw [Bop.rank] at key
  linarith only [key, cheap, b₁, b₂, big, mark, sat, split, move, mul_le_mul_of_nonneg_left mass (rk_nonneg (π m).val.range), mul_le_mul_of_nonneg_right rank t.le,
    mul_le_mul_of_nonneg_right (rk_le_one (π m).val.range) (mul_pos z t).le]

end SteinbergForms.Filling.Chow.Marked
