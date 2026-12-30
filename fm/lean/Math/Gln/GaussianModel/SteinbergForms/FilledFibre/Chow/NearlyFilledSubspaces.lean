import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ThetaConfiguration
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedOperators
import Gln.GaussianModel.SteinbergForms.Local.TubeConfigurations
import Gln.GaussianModel.SteinbergForms.Theta.SolutionJets
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local Local.Lengths Theta
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj)
open SteinbergForms.Leaf (Shtuka)
open Cells (apart)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {G H Δ A I J α : Type} [Group G] [Group H] [TopologicalSpace H] [Group Δ]
  {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} [Finite α] {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} {θ Θ η η₀ κ κ' β k r : ℝ}

theorem cost_latticeLength_div_mono [Finite J] {T : J → Bop K} {Λ} (h : ∀ j, ‖T j‖ ≤ 1) (l : Λ ≤ ball 0) (p : 0 < θ) (q : θ ≤ Θ) :
    cost (sol T 0) θ Λ / θ ≤ cost (sol T 0) Θ Λ / Θ := by
  obtain ⟨X, rfl⟩ := Bop.exists_lattice Λ
  simpa only [cost_latticeLength_sol_eq_len, opLength_mul h] using opLength_div_mono (Y := fun _ => ⊥) (fun j => mul_int (h j) (Bop.norm_le_one_iff.2 l)) p q

theorem exists_apart_translate (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (p : 0 < r) : ∃ τ > 0, ∀ y z, apart y z ≤ τ → apart (y.translate b) (z.translate b) ≤ r := by
  have c : Continuous fun (x : Fin n → Fin n → SteinbergForms.Leaf.Roots Cl) i j => ∑ k, b k j • x i k := by fun_prop
  obtain ⟨τ, q, h⟩ := Metric.continuous_iff.1 c 0 r p
  refine ⟨τ / 2, half_pos q, fun y z l => le_of_eq_of_le ?_ (h (z.entry - y.entry) (by rw [dist_zero_right]; exact l.trans_lt (half_lt_self q))).le⟩
  rw [dist_eq_norm, apart]; congr 1; ext i j : 2
  simp [Shtuka.entry_translate, smul_sub]

theorem exists_projs {S : Set Site} (c : S.Countable) (Z : I → K.Sub Unit) [h : HasLim (K := fun _ => K) Z] (o : ∀ i, On Sᶜ (Z i)) :
    ∃ π : I → Bop K, Limited 𝒱 π ∧ ∀ i, IsProj (π i) ∧ (π i).On Sᶜ ∧ (π i).val.range = Z i := by
  obtain ⟨T, t, z⟩ := h
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ (c.union t)
  have (i : I) : ∃ π : Bop K, π.On (S ∪ T ∪ range u) ∧ IsProj π ∧ π.On Sᶜ ∧ π.val.range = Z i := by
    obtain ⟨π, a, b, d, e⟩ := Bop.exists_proj_off c (o i)
    obtain ⟨g, f, l⟩ := Points.exists_perm_into (U := range u) (c.union t) ((infinite_range_of_injective inj).mono (range_subset_iff.2 fun j => ⟨mem_range_self j, new j⟩)) π.val.graph
    exact ⟨g • π, by rwa [Hom.map_graph] at l, .perm ⟨by simpa, d⟩ g, (a.perm g).mono (image_subset_iff.2 fun x n m => n (by rwa [← g.injective (f _ (.inl m))])),
      by rw [← Bop.span_lattice, Bop.lattice_perm, span_move, Bop.span_lattice, e, On.fixed (z i) fun s m => f s (.inr m)]⟩
  choose π a b using this
  exact ⟨π, ⟨⟨_, (c.union t).union (countable_range u), a⟩, 1, .of_forall fun i => by simpa using (b i).1.deep⟩, b⟩

variable (𝒱) in
structure Slope (f : I → ℝ → ℝ) (c : ℝ) : Prop where
  le : ∀ ε > 0, ∀ θ > 0, ∀ᶠ m in 𝒱, f m θ ≤ (c + ε) * θ
  ge : ∀ ε > 0, ∀ᶠ θ in atTop, ∀ᶠ m in 𝒱, (c - ε) * θ ≤ f m θ

variable (𝒱) in
def Problem.AddsSmallColength (P : Problem K n G) (k κ β : ℝ) (x : I → G × Shtuka Cl n) (a : I → Bop K) : Prop :=
  ∀ C, ∃ F, ∀ θ > 0, ∀ᶠ m in 𝒱, ∀ L ∈ P.inst C ((k + 1) * θ) (x m).1 (x m).2,
    cost L θ (P.old ⊔ (a m).lattice) + cost L (k * θ) P.old ≤ ((k + 1) * κ + β) * θ + F

namespace Marked
variable [AdicField σ K] (p : Marked K A α) {𝒮 : Sections σ A toH mat} {x : Family V.K A}

abbrev config (x : Family V.K A) (η : ℝ) := (x p.degree).comap (p.lowered η)

variable (V) in
abbrev mark (j : α) : V.K.Sub Unit := V.diag one_pos (p.marks.mark j)

theorem exists_ops {g U} (h : 𝒮.Converges V g U x) : ∃ (C : ℝ) (s : I → A × ℝ → Bop K), (∀ m j, ‖s m j‖ ≤ 1) ∧ (∀ m j, (s m j).On (range p.u)) ∧
    (∀ D η, ∀ᶠ m in 𝒱, sol (fun j => s m (p.lowered η j) * p.marks.factor j) 0 ∈ p.insts 𝒮 (g m) (U m) C D η) ∧
    (∀ η, Slope 𝒱 (fun m => (s m (p.lowered η none)).len) (p.config x η).mass) ∧
    ∀ η (Z : I → K.Sub Unit) [HasLim (K := fun _ => K) Z], (∀ m, On (range p.u)ᶜ (Z m)) →
      Slope 𝒱 (fun m => p.marks.length (fun j => s m (p.lowered η j)) (Z m)) (1 - (p.config x η).countIn (p.mark V) (V.lim Z)) := by
  obtain ⟨C, M, -, good, lim⟩ := h p.degree
  choose R f l using fun m => exists_full K (fun i => Fin (𝒮.dim (g m) p.degree (M m).level i)) p.injective
  have key {J : Type} [Finite J] (q : J → A × ℝ) (Y : I → J → K.Sub Unit) [∀ j, HasLim (K := fun _ => K) (Y · j)] (o : ∀ m j, On (range p.u)ᶜ (Y m j)) :
      Slope 𝒱 (fun m => opLength (fun j => ops K (R m) ((M m).mat ()) (q j)) (Y m)) (1 - ((x p.degree).comap q).count fun j => V.lim (Y · j)) := by
    have e (m θ) := length_chart (R := R m) (Y := Y m) ⟨(f m).one, fun j => On.mono (o m j) (compl_subset_compl.2 (l m))⟩ (fun j => (M m).mat () (q j)) θ
    rw [lim q Y, sub_sub_cancel]
    refine ⟨fun ε z θ t => (limTest_le_iff.1 le_rfl θ t _ (lt_add_of_pos_right _ z)).mono fun m h => (e m θ).ge.trans ((div_le_iff₀ t).1 h), fun ε z => ?_⟩
    obtain ⟨θ, t, h⟩ := le_limTest_iff.1 le_rfl _ (sub_lt_self (limTest 𝒱 (fun m j => (M m).mat () (q j)) Y) z)
    exact (eventually_ge_atTop θ).mono fun Θ l => h.mono fun m h => ((le_div_iff₀ (t.trans_le l)).1 (h.trans (Local.test_mono _ _ t l))).trans (e m Θ).le
  refine ⟨C, fun m => ops K (R m) ((M m).mat ()), fun _ => norm_ops, fun m _ => (on_ordOp ..).mono (l m),
    fun D η => (good D).mono fun m h => ⟨_, M m, (), R m, f m, l m, h, rfl⟩, fun η => ?_, fun η Z _ o => ?_⟩
  · convert key (fun _ : Unit => p.lowered η none) (fun _ _ => ⊥) fun _ _ => Class.bot _ using 1
    · ext m θ; refine (len_image _ _ _ ((Bop.lattice_within _).trans (by within))).trans ?_; rw [opLength]; congr 1; ext; simp [opSol]
    · simp [Config.mass, Config.count_unique]
  have (j : Option α) : HasLim (K := fun _ => K) fun m => j.elim (Z m) p.marks.mark := by cases j <;> dsimp <;> infer_instance
  convert key (p.lowered η) (fun m j => j.elim (Z m) p.marks.mark) fun m => Option.forall.2 ⟨o m, fun j => on_range ((p.marks.on_proj j).mono (by simp))⟩ using 2
  rw [Config.countIn]; congr 1; ext (_ | j) : 1; exacts [rfl, V.diag_apply ..]

variable [NeZero n] {ι : G →* H} {h : H} {b : GL (Fin n) ℚ_[ℓ]}

variable (𝒮 ι h b) in
def HasLowColengthSubspace (r β κ : ℝ) : Prop := ∀ g, ∀ z ∈ offGraphs n, ∀ N ∈ Kummer.near (z.translate b),
  ∃ (I : Type) (𝒱 : Ultrafilter I) (V : ValuedPow 𝒱 1 K) (y : I → Shtuka Cl n) (x : Family V.K A), range y ⊆ N ∧
    𝒮.Converges V (fun _ => ι g * h) (fun m => tube (y m) r) x ∧ ∃ Z, On (range p.u ∪ p.marks.S)ᶜ Z ∧ β < rk Z ∧
      1 - (p.config x 0).countIn (p.mark V) Z + (p.config x 0).mass * rk Z ≤ κ

set_option maxHeartbeats 600000 in
theorem fills [TopologicalSpace G] [IsTopologicalGroup H] (cont : Continuous ι) (rich : p.HasLowColengthSubspace 𝒮 ι h b r β κ) (pos : 0 < r) (e : 0 < η₀) (lt : κ < κ') :
    (p.problem 𝒮 ι h b r η₀).Fills univ (β / 2) (κ' / 2) := by
  intro Y _ t C₁
  obtain ⟨ε, z, rfl⟩ : ∃ ε > 0, κ' = κ + 9 * ε := ⟨(κ' - κ) / 9, by linarith, by ring⟩
  obtain ⟨δ, thick, d0⟩ := ((Cells.tame_thick (t.translate b.det_ne_zero)).and self_mem_nhdsWithin).exists
  obtain ⟨C, ⟨read, shift⟩, hC⟩ := (((𝒮.readable_tame thick pos).and (thick.shift pos)).and (eventually_ge_atTop (max (C₁ / 7) 1))).exists
  rw [max_le_iff] at hC
  have := p.scale_pos; have C0 := one_pos.trans_le hC.2
  refine ⟨6 * p.scale * C, fun Θ => ?_⟩
  obtain ⟨W, w, cmp⟩ := p.compare 𝒮 z
  have deep (Θ : ℝ) : ∀ᶠ D in atTop, 2 * Θ ≤ D ∧ 2 * Θ ≤ η₀ / 2 * D :=
    (eventually_ge_atTop _).and ((tendsto_id.const_mul_atTop (half_pos e)).eventually_ge_atTop _)
  obtain ⟨D, hD⟩ := (deep Θ).exists
  obtain ⟨ρ, r0, shift⟩ := shift D
  obtain ⟨τ, t0, near⟩ := exists_apart_translate (n := n) b.1 (lt_min d0 r0)
  refine ⟨_, (show Continuous fun u => h⁻¹ * ι u * h by fun_prop).tendsto' 1 1 (by simp) w, τ, t0, fun g y m => ?_⟩
  obtain ⟨I, 𝒱, V, ys, x, mem, conv, Z, o', big, low⟩ := rich g y (t.log_ne m) _ (preimage_mem_comap (Metric.closedBall_mem_nhds _ (lt_min d0 r0)))
  obtain ⟨Z, _, o, -, -, rfl⟩ := V.exists_lim_between_off (A := fun _ => ⊥) (B := fun _ => ⊤) ((countable_range _).union p.marks.countable) o' (fun _ => Class.bot _)
    (fun _ => Class.top _) (by simp) (by simp) (by simp)
  obtain ⟨C', s, int, on, inst, mass, count⟩ := p.exists_ops conv
  obtain ⟨T, ⟨T0, hT⟩, small⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop Θ)).and ((tendsto_id.const_mul_atTop z).eventually_ge_atTop (6 * p.scale * max C' C))).exists
  obtain ⟨D', hD', le⟩ := ((deep T).and (eventually_ge_atTop D)).exists
  obtain ⟨i, ⟨⟨inst, mass⟩, count⟩, big, rank⟩ := ((((inst D' 0).and ((mass 0).le ε z T T0)).and ((count 0 Z fun i => On.mono (o i) (by simp)).le ε z T T0)).and
    (((V.tendsto_rk Z).eventually_const_lt big).and (((V.tendsto_rk Z).const_mul (p.config x 0).mass).eventually_lt_const (lt_add_of_pos_right _ z)))).exists
  obtain ⟨π, off, a, c, ran⟩ := Bop.exists_proj_off ((countable_range _).union p.marks.countable) (o i)
  obtain ⟨X, proj, new, off, rk, eq⟩ := p.marks.exists_proj (s := fun j => s i (p.lowered 0 j)) (fun _ => int ..) (fun _ => on ..) ⟨by simpa, c⟩ off
  rw [Bop.rank.eq_1 π, ran] at rk eq
  refine ⟨X, proj, new, off, by linarith, fun u v y' m' d θ ⟨θ0, hθ⟩ L ⟨E, η, e₁, e₂, l⟩ => ?_⟩
  replace mem : apart (y.translate b) (ys i) ≤ min δ ρ := mem_closedBall_iff_norm.1 (mem (mem_range_self i))
  have inside : ∃ z ∈ (·.translate b) '' Y, apart z (ys i) ≤ δ := ⟨_, ⟨y, m, rfl⟩, (le_min_iff.1 mem).1⟩
  obtain ⟨S, M, pt, good⟩ := read _ inside (ι g * h) p.degree D'
  obtain ⟨R, f, sites⟩ := exists_full K (fun i => Fin (𝒮.dim (ι g * h) p.degree M.level i)) p.injective
  have mid : _ ∈ p.insts 𝒮 _ _ C D' (η₀ / 2) := ⟨S, M, pt, R, f, sites, good, rfl⟩
  let P := p.problem 𝒮 ι h b r η₀
  have bdd : (1 - p.marks.new).lattice ⊔ X.lattice ≤ ball 0 := sup_le (Bop.deep_iff.1 P.isProj.compl.deep) (Bop.deep_iff.1 proj.deep)
  have lies : Lies (range p.u)ᶜ ((1 - p.marks.new).lattice ⊔ X.lattice) := by
    have : p.marks.new.On (range p.u)ᶜ := P.on_new.mono fun _ => And.right
    exact Class.sup _ (Bop.On.lattice (.sub .one this)) off.lattice
  have one := rk_le_one (span ((1 - p.marks.new).lattice ⊔ X.lattice))
  have c₁ := cmp (instances_mono inst (le_max_left C' C) le_rfl) (instances_mono mid le_sup_right le_rfl)
    ((Shift.refl (antitone_tube _ pos) (by positivity)).covers w) (le_max_of_le_right hC.2) le_rfl T0 hD'.1 (by simpa using hD'.2) bdd lies
  have c₂ := cmp (instances_mono mid le_rfl ((min_le_left D E).trans le)) (instances_mono l hC.1 inf_le_right) ⟨1, ⟨_, v, by simp [mul_assoc]⟩, by
    simpa using (shift _ ⟨_, ⟨y', m', rfl⟩, (Cells.apart_self _).trans_le (le_of_lt d0)⟩ _ inside
      (le_min_iff.1 (Cells.apart_trans ((Cells.apart_comm ..).trans_le mem) (near _ _ d))).2).of_le (min_le_left D E)⟩ hC.2 (by positivity) θ0
    (le_min (by linarith) e₁) (by have : η₀ < η := by nlinarith
                                  obtain h | h := min_choice D E <;> rw [h] <;> nlinarith) bdd lies
  grw [one] at c₁ c₂
  rw [eq] at c₁
  have c₃ := cost_latticeLength_div_mono (T := fun j => ops K R (fun j => M.mat pt (p.lowered (η₀ / 2) j)) j * p.marks.factor j)
    (fun j => mul_int (norm_ops j) (p.marks.factor_spec j).1) bdd θ0 (hθ.trans hT)
  replace c₃ := (div_le_iff₀ θ0).1 (c₃.trans (c := (κ + 7 * ε) / 2) <| (div_le_iff₀ T0).2 <| c₁.trans <| by
    have := rk_nonneg (Z i)
    grw [mass, count]
    nlinarith [mul_le_mul_of_nonneg_right (rk_le_one (Z i)) (mul_pos z T0).le, show _ ≤ ε * T from small])
  exact c₂.trans (by rw [marked]; linarith)

theorem excess_columns_le [IsScaled V] {y : I → G × Shtuka Cl n} {a : I → Bop K}
    (conv : 𝒮.Converges V (fun m => ι (y m).1 * h) (fun m => tube ((y m).2.translate b) r) x) (cheap : (p.problem 𝒮 ι h b r η₀).AddsSmallColength 𝒱 k κ β y a)
    (lim : Limited 𝒱 a) (new : ∀ m, p.marks.new * a m = a m ∧ ‖a m‖ ≤ 1 ∧ (a m).On (range p.u)ᶜ) (lt : η₀ < η) (k0 : 0 < k) (j)
    {X : V.K.Sub Unit} (oX : On (range p.u ∪ p.marks.S)ᶜ X) :
    (p.config x η).mass * exc (limitBoundedOperator V (p.marks.v j * p.marks.w 1 * a ·)).val.range X ≤
      β + (k + 1) * (κ - (1 - (p.config x η).countIn (p.mark V) ⊥) / 2) + ((p.config x η).countIn (p.mark V) ⊤ - (p.config x η).countIn (p.mark V) X) := by
  have c := (countable_range p.u).union p.marks.countable
  obtain ⟨Z, _, o, -, -, e⟩ := V.exists_lim_between_off (A := fun _ => ⊥) (B := fun _ => ⊤) c oX (fun _ => Class.bot _) (fun _ => Class.top _) (by simp) (by simp) (by simp)
  obtain ⟨π, lπ, proj⟩ := exists_projs (𝒱 := 𝒱) c Z o
  obtain ⟨C, s, int, on, inst, mass, count⟩ := p.exists_ops conv
  obtain ⟨F, cheap⟩ := cheap (7 * C)
  have ls : Limited 𝒱 (s · (p.lowered η none)) := ⟨⟨_, countable_range _, fun _ => on ..⟩, 1, .of_forall fun _ => int ..⟩
  have r₁ : (p.config x η).mass ≤ (limitBoundedOperator V (s · (p.lowered η none))).rank := le_of_forall_pos_le_add fun ε z => sub_le_iff_le_add.1 <|
    ge_of_tendsto (Bop.tendsto_len _) <| by
      filter_upwards [(mass η).ge ε z, eventually_gt_atTop 0] with θ h t using (le_div_iff₀ t).2 (ge_of_tendsto (tendsto_len_limitBoundedOperator V θ ls) h)
  have r₂ (X : Bop V.K) : exc X.val.range (V.lim Z) ≤ ((1 - limitBoundedOperator V π) * X).rank := by
    have := lπ.tame.sites
    have l := V.lim_mono (X := fun m => (π m).val.graph) (Y := fun m => (Z m).comap .snd) (.of_forall fun m => by rw [← Lin.Sub.map_le_iff, ← (proj m).2.2]; simp [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage])
    rw [(lπ.tends V).lim, V.lim_comap_snd] at l
    rw [Bop.rank, Bop.range_mul, Lin.Map.rk_image]
    gcongr; intro v z
    have e : (limitBoundedOperator V π).val v = v := (sub_eq_zero.1 (by simpa using z)).symm
    simpa [e] using @l (Sum.elim v ((limitBoundedOperator V π).val v)) (show (limitBoundedOperator V π).val.graph.Rel v _ by simp)
  have off (i) := (p.marks.on_copies i).imp (·.mono p.marks.disjoint.subset_compl_left) (·.mono p.marks.disjoint.subset_compl_left)
  have := (limitBoundedOperator V (s · (p.lowered η none))).rank_nonneg
  refine (mul_le_mul r₁ (e ▸ r₂ _) (exc_nonneg ..) this).trans ?_
  rw [← limitBoundedOperator_one V, ← limitBoundedOperator_sub V, ← limitBoundedOperator_mul V, ← (on_limitBoundedOperator V (.of_forall (on · _))).rank_mul (on_limitBoundedOperator V (.of_forall fun m =>
    .mul (.sub .one ((proj m).2.1.mono (by simp))) (((off j).1.mul (off 1).2).mul (new m).2.2))) disjoint_compl_right, ← limitBoundedOperator_mul V]
  refine le_of_forall_pos_le_add fun δ d0 => le_of_tendsto (Bop.tendsto_len _) ?_
  obtain ⟨ε, z, rfl⟩ : ∃ ε > 0, δ = (k + 7) / 2 * ε := ⟨2 * δ / (k + 7), by positivity, by field_simp⟩
  have bot := (count η (fun _ => ⊥) fun _ => Class.bot _).ge ε z
  filter_upwards [bot, (tendsto_id.const_mul_atTop k0).eventually bot, (count η (fun _ => ⊤) fun _ => Class.top _).ge ε z, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop z).eventually_ge_atTop F] with θ b₁ b₂ top t big
  obtain ⟨D, d₁, d₂⟩ := ((eventually_ge_atTop (2 * ((k + 1) * θ))).and ((tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop (4 * ((k + 1) * θ)))).exists
  refine (div_le_iff₀ t).2 (le_of_tendsto (tendsto_len_limitBoundedOperator V θ) ?_)
  filter_upwards [b₁, b₂, top, (count η Z fun i => On.mono (o i) (by simp)).le ε z θ t, inst D η, cheap θ t] with m b₁ b₂ top mark inst cheap
  replace cheap := cheap _ ⟨D, η, d₁, d₂, instances_mono inst (by linarith) le_rfl⟩
  have i (j) := int m (p.lowered η j); have o (j) := on m (p.lowered η j)
  have key := p.marks.len_le_jets i o (proj m).1 ((proj m).2.1.mono (by simp)) (p.marks.w 1 * a m) θ
  have u := p.marks.cost_latticeLength_sup_eq_half_add_len_jets i o (N := (p.marks.w 1 * a m).lattice) (by
    rw [Marks.w, ← p.marks.copies.mul_w, mul_assoc]; exact Bop.lattice_mul_le _ (mul_int (by simpa using p.marks.copies.deep_w 1) (new m).2.1)) θ
  rw [← Bop.lattice_mul, ← mul_assoc, ← Marks.new, (new m).1] at u
  simp only [Problem.old, problem, u, p.marks.cost_latticeLength_compl_eq_half i o] at cheap
  simp only [id, V.lim_bot, V.lim_top, e, (proj m).2.2] at b₁ b₂ top mark big key
  have v := (p.marks.on_copies j).1
  rw [← Bop.len, ← mul_assoc, mul_assoc (p.marks.v j), ((((o none).commute v p.marks.disjoint).mul_left
    ((Commute.one_left _).sub_left ((proj m).2.1.commute v (by simp [Set.disjoint_left]))))).left_comm]
  grw [Bop.len_mul_le_right (by simpa using p.marks.copies.deep_v j)]
  linarith

end Marked
end SteinbergForms.Filling.Chow
