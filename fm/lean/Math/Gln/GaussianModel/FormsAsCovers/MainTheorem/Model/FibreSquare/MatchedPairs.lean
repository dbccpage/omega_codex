import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GoodPlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ProductNumbers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.DensePairs

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Place FormsAsCovers.Graph Filter Topology NumberField GaussianTensorProducts.Product.Transfer FormsAsCovers.Period
open Over (Wide extra)
open GaussianFoundations (Lin World)

theorem livesOn_extra {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {Q S} {f : (ℕ →₀ ℝ) →+ E} (dim : m = d + 1) (p : IsPolytope Q)
    (new : ∀ i, ∀ ε > 0, ∀ᶠ t in 𝓝 0, Below Y d Q (fun G => |G (f (.single i t))|) ε) (h : LivesOn Y S) {s : Set (ℕ →₀ ℝ)} (count : s.Countable) :
    LivesOn Y {G ∈ S | ∃ y, ∀ χ ∈ s, extra y χ = G (f χ)} := by
  obtain ⟨φ, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (ℕ × ℕ) × ℕ) := inferInstance
  have (j : ℕ) : ∃ q : ℚ, Below Y d Q (fun G => |G (f (.single (e j).1.2 (q - φ (e j).1.1 (e j).1.2)))|) ((1 / 2) ^ j) ∧ dist (q - φ (e j).1.1 (e j).1.2) 0 < (1 / 2) ^ j :=
    Rat.denseRange_cast.mem_nhds ((tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually ((new (e j).1.2 ((1 / 2) ^ j) (by positivity)).and
      (Metric.ball_mem_nhds (0 : ℝ) (ε := (1 / 2) ^ j) (by positivity))))
  choose q below near using this
  refine (h.summable ⟨p, _, summable_geometric_two, below⟩ dim).mono fun G ⟨m, _, sum⟩ => ⟨m, fun i => G (f (.single i 1)), fun χ k => ?_⟩
  obtain ⟨a, rfl⟩ := sub k
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) ((map_finsuppSum (G.comp f) _ _).symm.trans (congrArg _ (φ a).sum_single))
  have far : Tendsto (fun j => e.symm ((a, i), j)) atTop atTop := (e.symm.injective.comp (Prod.mk_right_injective _)).nat_tendsto_atTop
  have x := (squeeze_zero (fun _ => dist_nonneg) (near · |>.le) summable_geometric_two.tendsto_atTop_zero).comp far
  have y := sum.tendsto_atTop_zero.comp far
  let g : ℝ →+ ℝ := G.comp (f.comp (Finsupp.singleAddHom i))
  have eq (t) : G (f (.single i t)) = g t := rfl
  have rat (q : ℚ) : g q = q * g 1 := by simpa using map_ratCast_smul g ℝ ℝ q 1
  simp only [Function.comp_def, e.apply_symm_apply, eq, map_sub g, rat] at x y
  exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique (((tendsto_sub_nhds_zero_iff.1 (tendsto_iff_dist_tendsto_zero.2 x)).mul_const (g 1)).sub_const (g (φ a i))).abs y))

theorem Transfers.restrict {E E' E₁ : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E₁] {a m d : ℕ} {Z : Numbers E a} {Y : Numbers E' m} {g : E₁ →+ E'} {f}
    (h : Transfers Z Y d (g.comp f)) : Transfers Z (Y.comap g) d f := fun _ _ φ u a l _ k => by
  simpa only [Numbers.comap_num, map_mul, map_pow, map_map] using h φ u a l (k.map g)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

theorem exists_det (p : Pair n) {c : Chain (base n)} (f : c.IsFixed) (e : c.val = p.det.val) : ∃ q : Pair n, q.chain = p.chain ∧ q.det = c ∧ q.val = p.val :=
  ⟨⟨p.chain, c, p.fixed, f, fun a => by rw [← p.first, ← val_anomalyExponent, e, val_anomalyExponent], fun a => by rw [← p.second, ← val_fmirror_anomalyExponent, e, val_fmirror_anomalyExponent]⟩,
    rfl, rfl, congrArg p.chain.val.coprod e⟩

@[simp] theorem val_basic (q : Pair n × (ℕ → ℝ)) (χ) : Over.val q (basic n χ) = q.1.det.val χ.1 + extra q.2 χ.2 := by simp [Over.val, basic, Pair.val]

variable [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n} {T : Total.Core 𝓖 𝓗 S} (full : T.IsFull)

variable (T) in
def _root_.FormsAsCovers.Summit.Total.Core.Keeps (R : Set (Pair n)) : Prop := ∀ ⦃E : Type⦄ [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {f S}, m = d + 1 →
  Transfers T.count.numbers Y d f → LivesOn Y S → LivesOn Y {G ∈ S | ∀ p : Pair n, IsRound p.chain → p.val = G.comp (f.comp (.inl ..)) → p ∈ R}

def candidates (R : Set (Pair n)) : Set (Val (Wide n)) := Over.val '' {q | IsRound q.1.chain ∧ ∀ p : Pair n, IsRound p.chain → p.val = q.1.val → p ∈ R}

def matched (R : Set (Pair n)) : Set (Val (Fin 2 → Wide n)) := {G | ∀ i, G.comp (side i) ∈ candidates R ∧ ∀ χ, G (side i (basic n χ)) = G (side 0 (basic n χ))}

variable (𝓖 𝓗 S) in
def both := ∑ i : Fin 2, (units 𝓖 𝓗 S (u := 1) i).comp (Pi.evalAddMonoidHom (fun _ => Wide n) i)

theorem both_side (i) : (both 𝓖 𝓗 S).comp (side i) = units 𝓖 𝓗 S i := sum_comp_single ..

abbrev square := source full (u := 1) (N := 2 * frank n - 1 + (2 * frank n - 2) + 1) (by have := T.rank; omega)

abbrev numbers := (square full).numbers.comap (both 𝓖 𝓗 S)

theorem isProduct_square : IsProduct (numbers full) T.count.numbers (2 * frank n - 2) (basic n) side := (isProduct full _).comap both_side

theorem transfers_side (i) : Transfers T.count.numbers (numbers full) (2 * frank n - 1 + (2 * frank n - 2)) (side i) :=
  .restrict (both_side (𝓖 := 𝓖) (𝓗 := 𝓗) (S := S) i ▸ (transfers_source full _ rfl).of_leads ((isProduct full _).leads i))

theorem livesOn_matched [IsGauss (Fld n)] {R} (keeps : T.Keeps R) : LivesOn (numbers full) (matched R) := by
  have round : LivesOn (numbers full) {G | ∀ i, (∃ p : Pair n, IsRound p.chain ∧ p.val = G.comp ((side i).comp (.inl ..))) ∧
      ∀ χ, G (side i (basic n χ)) = G (side 0 (basic n χ))} := by
    refine (livesOn_comap (livesOn_trivial (livesOn_orders (square full).𝓚 (square full).𝓢 (square full).dim rfl (exists_const full ·) (T := (chains 𝓖 𝓗 _ ·.1))
      (hasOrders 𝓗 _ T.uses.choose_spec ·.1)) (Set.countable_iUnion fun i : Fin 2 => countable_anomalies.image fun φ => units 𝓖 𝓗 S (u := 1) i (φ, 0))
      (Set.iUnion_subset fun i => Set.image_subset_iff.2 fun _ m => expo_mem_nullDivisorUnits full _ i (anomalies_trivial T m))) _).mono ?_
    rintro _ ⟨G, ⟨h, z⟩, rfl⟩ i
    have e (i φ) : G.comp (both 𝓖 𝓗 S) (side i φ) = G (units 𝓖 𝓗 S i φ) := congrArg G (DFunLike.congr_fun (both_side i) φ)
    exact ⟨(exists_pair (G := G.comp (expo 𝓖 𝓗 S i)) (fun b => Set.mem_of_eq_of_mem (AddMonoidHom.ext fun ψ => by exact congrArg (-G ·) (copyExponentMap_single i b ψ)) (h (.at' i b)))
      fun φ m => z _ (Set.mem_iUnion_of_mem i ⟨φ, m, rfl⟩)).imp fun _ => .imp_right (·.trans (AddMonoidHom.ext fun φ => (e i (φ, 0)).symm)),
      fun χ => by rw [e, e]; exact congrArg G (DFunLike.congr_fun (units_basic i 0) χ)⟩
  obtain ⟨A, p, C, below⟩ := (transfers_side full 0).exists_below ((isProduct_square full).covers 0).big Joined.two_mul_frank T.variety.Q
  refine Over.livesOn_of_countable fun s count => (livesOn_extra (f := (side 0).comp (.inr ..)) rfl p
    (fun j ε e => let ⟨δ, d, l⟩ := exists_pos_mul_lt e C; ((T.variety.sized S.steady).new j δ d).mono fun _ b => (below b).mono p l.le)
    (keeps rfl (transfers_side full 1) (keeps rfl (transfers_side full 0) round))
    (Set.countable_iUnion fun i => count.image (· i |>.2))).mono ?_
  rintro G ⟨⟨⟨h, a⟩, b⟩, y, lin⟩
  choose p r e using fun i => (h i).1
  have eq (i) : (∑ j, (Over.val (p j, y)).comp (Pi.evalAddMonoidHom (fun _ => Wide n) j)).comp (side i) = Over.val (p i, y) := sum_comp_single ..
  refine ⟨_, fun i => ⟨⟨(p i, y), ⟨r i, ?_⟩, (eq i).symm⟩, fun χ => ?_⟩, fun φ m => ?_⟩
  · rw [e]; fin_cases i; exacts [a, b]
  · rw [← AddMonoidHom.comp_apply, eq, ← AddMonoidHom.comp_apply _ (side 0), eq, val_basic, val_basic]
    simpa [Pair.val] using (DFunLike.congr_fun (e i) (0, χ.1)).trans (((h i).2 (χ.1, 0)).trans (DFunLike.congr_fun (e 0) (0, χ.1)).symm)
  refine (AddMonoidHom.finsetSum_apply ..).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) ((map_sum G ..).symm.trans (congrArg G (Finset.univ_sum_single φ))))
  exact (congrArg₂ (· + ·) (DFunLike.congr_fun (e i) (φ i).1) ((lin _ (Set.mem_iUnion_of_mem i ⟨φ, m, rfl⟩)).trans ((h i).2 (0, (φ i).2)).symm)).trans
    ((map_add (G.comp (side i)) ((φ i).1, 0) (0, (φ i).2)).symm.trans (congrArg _ (Prod.fst_add_snd _)))

end FormsAsCovers.Summit.Square
