import Gln.GaussianModel.SteinbergRankThree.Line.Frames.AdmissibleBasis
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.StandardFrames
import Gln.GaussianModel.SteinbergRankThree.Line.ExactFrameReduction
import Gln.GaussianModel.SteinbergRankThree.Line.Defs
import Gln.GaussianModel.MaassForms.Line.Frames.ExactReduction
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main

noncomputable section
namespace SteinbergRankThree.Line
open Maass GaussianFoundations GaussianFoundations.Galois Adic Filter Topology Polynomial Matrix Fractions
open GaussianFoundations.Nullstellensatz (SitedUltraproduct supported_of_on)
open Maass.Legs (Polys)
open Maass.Line.Fractions (hat_le_ker range_le_hat)
open GaussianFoundations.Ideles (Place pnorm)
variable {F : Type} [Field F] [NumberField F] {v : Place F} {τ : Scale} {𝒱 : Ultrafilter ℕ} {E : Type} [NontriviallyNormedField E] [CharZero E] {Q : Embedding v E}
  {L Ω k : Lin} [World L] [Tensor Ω] [Tensor k]

namespace Poles
variable {r : τ.outer 𝒱 → ℤ} {w : ℝ} {ι : τ.outer 𝒱 → Type} [∀ i, Fintype (ι i)] (P : Poles v r w ι) (m : ℕ)
  (fin : ∃ S C, ∀ i, (P.order (m, i)).support ⊆ S ∧ (P.order (m, i)).degree ≤ C * τ.N i)
include fin

omit [∀ i, Fintype (ι i)] in
theorem admissible_jets {j} (q : ∀ i, r (m, i) = j) (D) : ∃ a, Adic.Admissible a ∧ ∀ i : τ, (a i).map Q.pos = P.jets Q D (m, i) := by
  classical
  obtain ⟨S, C, h⟩ := fin
  obtain ⟨B, b⟩ := exists_orders_le D
  refine Embedding.Built.admissible (S := S ∪ (finite_sites (hasCompactSupport_div D) j 0).toFinset) (3 * (C + B)) fun i p u => ?_
  have l : (P.coord _ u).2 < P.order (m, i) (P.coord _ u).1 := P.mem_range.1 ⟨u, rfl⟩
  obtain ⟨x, y⟩ := of_orders_ne_zero (Nat.ne_zero_of_lt p.2)
  have : p.1.2 < B * τ.N i := p.2.trans_le (by simpa using b _ _ 1 _)
  exact (Q.built_series l (Finset.mem_union_left _ ((h i).1 (by simp; omega))) (Finset.mem_union_right _ (by
    simpa using ⟨q i ▸ x, subset_tsupport _ y.ne'⟩)) p.1.2).mono (by linarith [(h i).2]) |> (PowerSeries.coeff_mk ..).subst

theorem exists_polys [∀ i, DecidableEq (ι i)] (𝓜 : Matrices τ F Adic.Admissible L) (R : Chart fun i : τ => ι (m, i)) {W : ℝ} (p : 0 < W)
    (t : Tendsto (fun i => (Fintype.card (ι (m, i)) / τ.N i : ℝ)) τ.𝒰 (𝓝 W)) (n : 𝓜.act (R.kernel fun _ => 1) ≠ 0) :
    ∃ T : Polys 𝓜, T.sites = R.sites ∧ T.width = W ∧ (𝓜.act (R.kernel fun _ => 1)).range ≤ T.K 0 ∧ ∀ (d : F →₀ ℝ) a, Adic.Admissible a →
      (∀ i x, (∀ b, (X - C (Q.pos b)) ^ ⌊d b * τ.N i⌋₊ ∣ P.numerator Q (m, i) x) → (a i).map Q.pos *ᵥ x = 0) → T.K d ≤ (𝓜.act (R.kernel a)).ker := by
  classical
  obtain ⟨S, B, h⟩ := fin
  have sub (i) := (h i).1.trans (S.subset_insert 0)
  have (n : F →₀ ℕ) : ∃ g : F[X], g.map Q.pos = Q.zeros n := ⟨n.prod fun a j => (X - C a) ^ j, by
    simp [Embedding.zeros, Finsupp.prod, Polynomial.map_prod]⟩
  choose g hg using fun (i : τ) (u : ι (m, i)) => this (P.order (m, i) - .single (P.coord _ u).1 ((P.coord _ u).2 + 1))
  have sum (i) (x : ι (m, i) → F) : (∑ u, x u • g i u).map Q.pos = P.numerator Q (m, i) fun u => Q.pos (x u) := by
    simp [Polynomial.map_sum, hg, numerator, Fintype.linearCombination_apply]
  refine ⟨⟨_, R, g, W, p, t, fun i u => ?_, ?_, ?_, by convert n⟩, rfl, rfl, le_iSup₂_of_le _ Adic.Admissible.one (le_iSup_of_le (by simp) le_rfl),
    fun d a ha q => iSup₂_le fun b hb => iSup_le fun dvd => ?_⟩
  · rw [← natDegree_map Q.pos, hg, natDegree_lt_iff_degree_lt (by simp), P.card_eq]
    simpa [numerator] using P.degree_numerator Q (m, i) (Pi.single u 1)
  · obtain ⟨b, x, y⟩ := Embedding.Built.admissible (S := insert 0 S) (a := fun i => .of fun (n : ℕ) u => ((g i u).map Q.pos).coeff n) (6 * B) fun i n u => by
      rw [of_apply, hg]
      exact (Q.built_zeros (Finsupp.support_tsub.trans (sub i)) (by simp) n).mono (by grw [Finsupp.degree_mono tsub_le_self, (h i).2, mul_assoc])
    exact x.congr (.of_forall fun i => Matrix.map_injective Q.pos.injective ((y i).trans (by ext; simp)))
  · have (i : τ) (n : ℕ) : ∃ x : ι (m, i) → E, (∀ u, Q.Built (insert 0 S) (9 * B * τ.N i) (x u)) ∧ (n < Fintype.card (ι (m, i)) → P.numerator Q (m, i) x = X ^ n) := by
      rw [P.card_eq]; by_cases l : n < (P.order (m, i)).degree
      · obtain ⟨x, e⟩ := (P.range_numerator Q (m, i)).ge (x := X ^ n) (by simpa [mem_degreeLT])
        exact ⟨x, fun u => (Q.built_of_numer P.mem_range (sub i) (by simp) l.le e u).mono (by linarith [(h i).2]), fun _ => e⟩
      · exact ⟨0, fun _ => .zero, (absurd · l)⟩
    choose x built eq using this
    obtain ⟨b, adm, y⟩ := Embedding.Built.admissible (a := fun i => .of fun u n => x i n u) _ fun i u n => built i n u
    refine ⟨b, adm, .of_forall fun i n l => Polynomial.map_injective Q.pos Q.pos.injective ?_⟩
    rw [sum, Polynomial.map_pow, map_X, ← eq i n l]; exact congrArg _ (funext fun u => congr($(y i) u n))
  · have : 𝓜.act (R.kernel a) * 𝓜.act (R.kernel b) = 0 := by
      rw [← 𝓜.act_mul R ha hb, ← 𝓜.act_zero R]; congr 2; ext i u v'
      refine (map_eq_zero Q.pos).1 ((Q.pos.map_matrix_mul ..).trans (congrFun (q i (fun u => Q.pos (b i u v')) fun c => ?_) u))
      rw [← sum]; refine dvd_trans ?_ (Polynomial.map_dvd Q.pos (dvd i v' c)); simp
    intro x m
    obtain ⟨y, rfl⟩ : ∃ y, 𝓜.act (R.kernel b) y = x := by simpa using m
    simpa using congr($this y)

end Poles

variable [IsUltrametricDist E]

theorem IsLine.bridge [Complete k] {𝒜 : Adic (τ.outer 𝒱) E k} {C} (h : IsLine Q 𝒜 (·.1) C)
    (Λ : SitedUltraproduct 𝒱 (fun _ => L) Ω) (hat : Point Ω k) {𝓜 : Matrices τ F Adic.Admissible L} (line : Legs.ExactLine 𝓜)
    (act : ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F), (∀ m, Adic.Admissible fun i => a (m, i)) → (Bounded fun i => (a i).map Q.pos) →
      hat (Λ.lim fun m => (𝓜.act ((R.slice m).kernel fun i => a (m, i))).graph) = (𝒜.op R fun i => (a i).map Q.pos).graph) : SteinbergRankThree.Legs.Bridge Λ hat 𝓜 C := by
  classical
  intro j S c w p
  have pos := Ideles.pnorm_pos v
  have top : Tendsto (fun m : ℕ => m + j) 𝒱 atTop := tendsto_atTop.2 fun n =>
    (Scale.eventually_outer.1 ((h.level.add j).tendsto.eventually_ge_atTop n)).mono fun _ h => h.exists.choose_spec
  let P := Poles.standard (h.level.add j) (tendsto_floor p.le)
  obtain ⟨R, dis, full⟩ := 𝒜.exists_chart (P.poly (h.level.add j))
    (((P.tendsto_card (h.level.add j).tendsto).eventually_ne p.ne').mono fun i z => by contrapose! z; simp [-card_slots]) c
  have fin (m) : ∃ S C, ∀ i, (P.order (m, i)).support ⊆ S ∧ (P.order (m, i)).degree ≤ C * τ.N i := ⟨centres v 0 (m + j), pnorm v ^ (m + j).toNat * ⌈w⌉₊, fun i =>
    ⟨fun a => by simp +contextual [P, standardOrder_apply], by
      rw [Poles.standard_order, degree_standardOrder, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.floor_le_of_le (by push_cast; gcongr; apply Nat.le_ceil))⟩⟩
  have one {Y : ℕ → L.Sub Unit} (s : ∀ m, On R.sites (Y m)) (l : ∀ᶠ m in 𝒱, (𝓜.act ((R.slice m).kernel fun _ => 1)).range ≤ Y m) :
      Tendsto (fun m => rk (Y m)) 𝒱 (𝓝 1) := by
    have := range_le_hat Λ (fun m => 𝓜.on_act (R.slice m) Adic.Admissible.one) (act R (fun _ => 1) (by simp) (by simp)) s l
    rw [funext fun _ => Matrix.map_one Q.pos Q.pos.map_zero Q.pos.map_one, ← 𝒜.top_eq, full, top_le_iff] at this
    convert Λ.tendsto_rk (supported_of_on R.sites.countable_toSet s); simpa using congrArg rk this.symm
  have ne : ∀ᶠ m in 𝒱, 𝓜.act ((R.slice m).kernel fun _ => 1) ≠ 0 := 𝒱.eventually_not.2 fun z => by
    simpa using one (Y := fun _ => ⊥) (fun _ => Class.bot _) (z.mono fun m z x => by rw [z]; simp [eq_comm])
  have polys := ne.mono fun m => P.exists_polys (Q := Q) m (fin m) 𝓜 (R.slice m) (W := pnorm v ^ (m + j).toNat * w) (by positivity)
    (((tendsto_floor (σ := τ) p.le).const_mul _).congr fun i => by rw [card_slots, degree_standardOrder]; simp [mul_div_assoc])
  have : Nonempty {T : Polys 𝓜 // T.sites = R.sites} := let ⟨_, T, s, _⟩ := polys.exists; ⟨T, s⟩
  simp only [Chart.slice_sites, ← exists_prop (a := Polys.sites _ = _), Subtype.exists'] at polys
  obtain ⟨U, u⟩ := polys.choice
  have on (d m) : On R.sites ((U m).1.K d) := by simpa only [(U m).2] using line.on_K (U m).1 d
  obtain ⟨T, mem, width, sites, ker⟩ := h.frame (j := j) P R (by simp) p fun z => by simpa using congrArg rk (full.symm.trans z)
  have wide : ∀ᶠ m : ℕ in 𝒱, (U m).1.width = (pnorm v : ℝ) ^ (m + j) * w := by
    filter_upwards [u, top.eventually_ge_atTop 0] with m u l; simp [u.1, ← zpow_natCast, l]
  refine ⟨T, mem, width, sites ▸ dis, (U ·), fun m => ((U m).2.trans sites.symm).le,
    tendsto_const_nhds.congr' (wide.mono fun m e => by simp [e, width, (zpow_pos pos _).ne']), @fun D d hd => ?_⟩
  have rank : rk (T.K D) = rk (Λ.lim fun m => (U m).1.K (d m)) := by
    have unit := T.rk_K 0
    rw [ker, 𝒜.ker_eq_top R fun _ _ _ => .of_forall fun _ p => by simpa using p.2] at unit
    rw [T.rk_K, width, show T.unit = 1 / w from eq_div_of_mul_eq p.ne' (by simpa [full, width, p.le] using unit.symm), mass_div]
    refine tendsto_nhds_unique ((((one (on 0) (u.mono fun _ u => u.2.1)).div_const w).mul (((tendsto_sum_sites (continuous_div D) (hasCompactSupport_div D)
      top 0).const_sub w).max tendsto_const_nhds)).congr' (wide.mono fun m e => ?_)) (Λ.tendsto_rk (supported_of_on R.sites.countable_toSet fun m => on _ m))
    have s : ((d m).sum fun _ t => t) = ∑ᶠ a ∈ disc v (m + j), D (addr v a) := by
      rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (by simp)]
      exact finsum_congr fun a => by rw [hd]; split <;> simp [*]
    have q := zpow_pos pos (m + j)
    rw [line.rk_K (d := d m) _ (fun a => by rw [hd]; split <;> simp), Polys.unit, e, s, sub_div' q.ne', ← zero_div (_ ^ (m + j)),
      max_div_div_right q.le]
    simp [mul_comm w]; ring
  refine (eq_of_le_of_rk_le ?_ (by simp [rank])).symm
  obtain l | l := le_or_gt w D.mass
  · exact (rk_eq_zero.1 (by simp [← rank, T.rk_K, width, l])).trans_le bot_le
  choose a adm eq using fun m => P.admissible_jets (Q := Q) m (fin m) (j := m + j) (fun _ => rfl) D
  obtain ⟨g, onto⟩ := Filter.skolem.1 ((Density.le (tendsto_degree_orders (h.level.add j).tendsto D) (P.tendsto_degree (h.level.add j).tendsto) l).mono fun i l =>
    let ⟨g⟩ := Function.Embedding.nonempty_of_card_le ((card_slots _).trans_le (l.trans (card_slots _).ge))
    (⟨_, fun s => ⟨_, Function.partialInv_left g.injective s⟩⟩ : ∃ g : Slots (standardOrder v (i.1 + j) ⌊w * τ.N i.2⌋₊) →
      Option (Slots (orders (i.1 + j) (τ.N i.2) D)), ∀ s, ∃ u, g u = some s))
  let b (i) : Matrix _ _ F := .of fun u v' => (g i u).elim 0 (a i.1 i.2 · v')
  have rows (i u) : (b i).map Q.pos u = fun v' => (g i u).elim 0 (P.jets Q D i · v') := by
    rw [← eq i.1 i.2]; ext; cases q : g i u <;> simp [b, q]
  have adm (m) : Adic.Admissible fun i => b (m, i) := (adm m).of_entries (.of_forall fun i u v' => by
    simp only [b, of_apply]; cases g (m, i) u; exacts [.inl rfl, .inr ⟨_, _, rfl⟩])
  have bd : Bounded fun i => (b i).map Q.pos := (P.bounded_jets Q D).imp fun _ h => h.mono fun i h u v' => by
    dsimp only; rw [rows]; cases g i u; exacts [by simp [Real.exp_nonneg], h ..]
  refine (hat_le_ker Λ (fun m => 𝓜.on_act (R.slice m) (adm m)) (act R b adm bd) (fun m => on _ m) (u.mono fun m u => u.2.2 _ _ (adm m) fun i x dvd => ?_)).trans ?_
  · have : P.jets Q D (m, i) *ᵥ x = 0 := (P.jets_eq_zero Q).2 (Q.zeros_dvd_iff.2 fun a => (pow_dvd_pow _ (by rw [hd, orders_apply]; split <;> simp)).trans (dvd a))
    ext u; change (b (m, i)).map Q.pos u ⬝ᵥ x = 0
    rw [rows]; cases g (m, i) u; exacts [zero_dotProduct x, congrFun this _]
  · rw [← top_inf_eq (Lin.Map.ker _), ← full, ← 𝒜.ker_kills R bd, ker]
    refine 𝒜.ker_mono R fun x _ n C => ((n C).and onto).mono fun i h s => ?_
    obtain ⟨u, q⟩ := h.2 s
    exact (congrArg (‖· ⬝ᵥ x i‖) ((rows i u).trans (by rw [q]; rfl))).ge.trans (h.1 u)

end SteinbergRankThree.Line
