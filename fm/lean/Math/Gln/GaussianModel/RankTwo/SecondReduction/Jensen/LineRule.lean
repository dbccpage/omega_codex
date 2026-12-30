import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.RegularRows
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Congruence MeasureTheory
open Lattices hiding move
open Congruence.Rows (Small line neighbour marked tubeLen lineMean)

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Q) {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} (T U : Set Site)
  (jets : G → K.Mod Unit → K.Mod Unit → ℝ) (A : G × Q → K.Sub Unit)

def Compares (r h η : ℝ) : Prop := ∀ M : K.Mod Unit, M ≋ ball 0 → Lies Uᶜ M → ∃ β, (∀ᶠ ρ in 𝒰, Small ρ η β) ∧
  ∀ {R L L' H S} (g), Lies S M → On (U ∪ T ∪ S)ᶜ R → Lies Uᶜ L → Lies Uᶜ L' → 0 ≤ H → L ≤ twist (-h) M → twist h M ≤ twist H L → L' ∈ Set.Icc (twist H L) L →
    |jets g L (L' ⊔ sub R) - tubeLen 𝒱 (A · ⊔ R) L L' g| ≤ H * β g * (r * (1 - rk R))

variable {𝒰 𝒱 T U jets A} {S : Set Site} {r d D h η : ℝ}

theorem exists_position {M : K.Mod Unit} {R : Fld → K.Sub Unit} {g} (cT : T.Countable) (cU : U.Countable) (d : Disjoint T U) (onT : ∀ z, On T (A z))
    (m : Lies S M) (a : ∀ z, On S (perm g (A z))) (r : ∀ a, On Sᶜ (R a)) :
    ∃ π S, (∀ z, perm π (perm g (A z)) = A z) ∧ Lies Uᶜ (move π M) ∧ Lies S (move π M) ∧ ∀ a, On (U ∪ T ∪ S)ᶜ (perm π (R a)) := by
  replace m := Lies.image m g⁻¹
  replace a (z) : On (⇑g⁻¹ '' S) (A z) := by simpa only [← perm_mul, inv_mul_cancel, perm_one] using On.image (a z) g⁻¹
  replace r (a) : On (⇑g⁻¹ '' S)ᶜ (perm g⁻¹ (R a)) := Equiv.image_compl .. ▸ On.image (r a) g⁻¹
  generalize ⇑g⁻¹ '' S = S at m a r
  obtain ⟨B, cB, onB⟩ := exists_on_family fun a => perm g⁻¹ (R a)
  obtain ⟨C, cC, onC⟩ := exists_lies (move g⁻¹ M)
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint (S := T ∩ S) (A := U ∪ T \ S) (cT.mono Set.inter_subset_left) (cB.union cC) (cU.union (cT.mono Set.sdiff_subset)) (by grind)
  have le := (Site.image_of_fix fix).superset
  refine ⟨σ * g⁻¹, σ '' S, fun z => by simpa [← perm_mul] using On.fixed (On.inter (onT z) (a z)) fix, ?_⟩
  simp only [move_mul, perm_mul]
  exact ⟨by sites, Lies.image m σ, fun a => by have := onB a; have := r a; generalize perm g⁻¹ (R a) = X at *; sites⟩

theorem exists_move_off {α : Type} [Countable α] {M : K.Mod Unit} {R : Fld → K.Sub Unit} (cT : T.Countable) (cU : U.Countable) (d : Disjoint T U)
    (onT : ∀ z, On T (A z)) (m : Lies Uᶜ M) (r : ∀ a, On Uᶜ (R a)) (L : α → K.Mod Unit) :
    ∃ σ, (∀ z, perm σ (A z) = A z) ∧ move σ M = M ∧ (∀ a, perm σ (R a) = R a) ∧ ∀ i, Lies Uᶜ (move σ (L i)) := by
  obtain ⟨B, sB, cB, onB⟩ := On.exists_countable_family r
  obtain ⟨C, sC, cC, onC⟩ := Lies.exists_countable m
  obtain ⟨S, cS, onS⟩ := exists_lies_family L
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint (cT.union (cB.union cC)) cS cU (by clear * - d sB sC; grind)
  exact ⟨σ, fun z => On.fixed (On.inl (onT z)) fix, Lies.fixed (Lies.inr (Lies.inr onC)) fix, fun a => On.fixed (On.inr (On.inl (onB a))) fix,
    fun i => Lies.compl (Lies.image (onS i) σ) off⟩

theorem tubeLen_le {L L' : K.Mod Unit} {R H} (onT : ∀ z, On S (A z)) (off : On Sᶜ R) (w : L ≋ ball 0) (pos : 0 ≤ H) (l : twist H L ≤ L') (g) :
    tubeLen 𝒱 (A · ⊔ R) L L' g ≤ H * (1 - rk R) * ultrafilterLimitMean 𝒱 fun q => exc ⊤ (A (g, q)) := by
  have le (q) : len L (L' ⊔ sub (A (g, q) ⊔ R)) ≤ H * (1 - rk R) * exc ⊤ (A (g, q)) := by
    refine (len_mono_right _ (sup_le_sup_right l _) (.trans_le (by simp) le_sup_left)).trans_eq ?_
    simp [len_twist_sup w pos, exc, (On.indep_compl (onT _) off).rk_sup, -Hom.map_sup]; ring
  rw [← Weight.const_mul]; exact Weight.mono _ le (.of_le (by simp) le)

theorem regular_of {T A : Finset G} {β W W' : G → ℝ} {c : ℝ} {u : Lattices.Lat → ℝ} (s : A ⊆ T) (near : ∀ g ∈ A, |W' g - W g| ≤ β g)
    (mem : ∀ g ∈ T, W g ∈ Set.Icc 0 (c + β g)) (pos : 0 ≤ c) (bad : ∀ g ∈ T, g ∉ A → W g ≤ β g ∧ c ≤ β g)
    (a : ∑ g ∈ A, max 0 (W' g - u (neighbour p g)) ≤ D * #T / p ^ 2) (b : ∑ g ∈ A, max 0 (u (neighbour p g) - W' g) ≤ D * #T / p ^ 2) : Rows.Regular p T D β W := by
  classical
  rw [← inter_eq_right.2 s, ← sum_ite_mem] at a b
  simp only [abs_le, Set.mem_Icc] at near mem
  refine ⟨fun x => max 0 (min c (u x)), (sum_le_sum fun g m => ?_).trans a, (sum_le_sum fun g m => ?_).trans b⟩ <;>
    (specialize near g; specialize mem g m; specialize bad g m; clear a b; grind)

set_option maxHeartbeats 800000 in
theorem Bezout.lineRule (b : Bezout p 𝒰 𝓕 T jets r D) (u : (𝒰 : Filter ℝ) ≤ atTop) (proper : Proper 𝓕) (cT : T.Countable) (cU : U.Countable)
    (disj : Disjoint T U) (onT : ∀ z, On T (A z)) (sys : Rows.IsSystem 𝒰 𝒱 ⊤ A r) (rank : ∀ g, jets g (ball 0) (ball 1) = ultrafilterLimitMean 𝒱 fun q => exc ⊤ (A (g, q)))
    (compare : Compares 𝒰 𝒱 T U jets A r h (η / 2)) (η0 : 0 < η) (η1 : η ≤ 1) (h0 : 0 ≤ h) (large : 24 ≤ η * p) (D0 : 0 ≤ D) (deg : (1 + η) * D < d) (γ) :
    Rows.LineRule p 𝒰 𝒱 𝓕 ⊤ (fun z => perm γ (A z)) r d h η := by
  classical
  intro M l R S w w' f lies onA onR
  rw [lat_top] at w w'
  have r0 := sys.pos
  have d0 : 0 < d := lt_of_le_of_lt (by positivity) deg
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have p24 : (24 : ℝ) ≤ p := by nlinarith
  have small (δ) (pos : 0 < δ) : ∀ᶠ ρ in 𝒰, Small ρ δ fun g => |jets g (ball 0) (ball 1) - r| := by
    simp only [rank]
    exact Rows.eventually_small u (by simp) (sys.rank.trans_lt pos) (by exact ((Rows.continuous_limitMean_rankModulo 𝒱 sys.continuous ⊤).measurable.sub_const r).abs)
  obtain ⟨l0, ϱ, -, ϱ0, rkR, -⟩ := cost_exists_factor_bounds p T jets proper f
  obtain ⟨s, alt⟩ := Rows.exists_altitude (η := η / 12) (by positivity)
  obtain ⟨ϵ, ⟨ϵ0, ϵ1⟩, tiny⟩ := Filter.Eventually.and (Ioc_mem_nhdsGT (show 0 < η / 24 by positivity)) (nhdsWithin_le_nhds
    (((continuous_mul_const (2 * (1 + 2 * h) * p ^ 2)).tendsto 0).eventually_le_const (u := d - (1 + η) * D) (by simpa))) |>.exists
  obtain ⟨B, δ, β₀, ρ₀, cB, dB, errors, jensen⟩ := b.jensen cT r0 small proper f (W := 12 * d / η + 2 * p * h) (by positivity) s ϵ0
  obtain ⟨π, S', fixA, offM, liesM, offR⟩ := exists_position cT (cU.union cB) (disj.union_right dB) onT lies onA onR
  have latM : move π M ≋ ball 0 := by simpa using And.intro (w.move π) (w'.move π)
  obtain ⟨β₁, small₁, compare⟩ := compare _ latM (Lies.mono offM (by simp))
  filter_upwards [errors, small₁, small (r * (η / 12)) (by positivity), u (eventually_affine p), u (eventually_ge_atTop ρ₀), u (eventually_ge_atTop 1),
    u (eventually_card_le p 2 s)] with ρ ⟨sδ, s₀⟩ s₁ sr sa big one even
  obtain ⟨β, eq, sβ⟩ : ∃ β : G → ℝ, (∀ g, β g = β₀ g + if Affine p g then 0 else 1) ∧ Small ρ (η / 12) β :=
    ⟨_, fun _ => rfl, (s₀.add sa).mono (by grw [ϵ1, ← le_sub_iff_add_le', div_le_iff₀ p0]; linarith)⟩
  obtain ⟨c, def_c⟩ : ∃ c : Lattices.Lat → ℝ, ∀ Λ, c Λ = 2 * lineMean ρ β Λ + (12 * d / η)⁻¹ * δ Λ + if altitude Λ ≤ s then 0 else 1 := ⟨_, fun _ => rfl⟩
  have sc : Small ρ (η / 3) (c ·) := by
    simp only [def_c]
    exact (((sβ.lineMean.const_mul zero_le_two).add ((sδ.mono (η' := d) (by nlinarith)).const_mul (by positivity))).add (alt ρ one)).mono (le_of_eq (by field))
  have δ0 (Λ) : 0 ≤ δ Λ := Λ.inductionOn sδ.nonneg
  have mδ : Measurable δ := measurable_from_quotient.2 sδ.measurable
  refine ⟨_, ((s₁.add (sr.const_mul (inv_pos.2 r0).le)).add (sβ.add sc)).mono (le_of_eq (by field)), fun Λ => (1 + η) * min (δ Λ) (12 * d / η) + (d - (1 + η) * D),
    by fun_prop, fun Λ => ⟨add_nonneg (by have := δ0 Λ; positivity) (by linarith), ?_⟩, ?_, ?_⟩
  · dsimp only; grw [min_le_right]; field_simp; nlinarith [show 0 ≤ η * (1 + η) * D by positivity]
  · have all := (sδ.const_mul (C := 1 + η) (by positivity)).add (.const ρ (sub_pos.2 deg).le)
    exact (integral_mono_of_nonneg (.of_forall fun g : G => add_nonneg (by have := δ0 g; positivity) (sub_pos.2 deg).le)
      (Rows.integrable_marked _ _ all.measurable all.bdd) (.of_forall fun g => by dsimp; gcongr; simp)).trans (all.le.trans (by simp))
  intro Λ θ v H L L' ⟨θ0, θ1⟩ v1 H1 top bot le ge
  have H0 : 0 ≤ H := by linarith
  have lat : L' ≋ ball 0 := ⟨top.trans_within (by simpa), w'.trans (by simpa using bot.within)⟩
  have H2 : H ≤ 2 * h := by
    by_contra! n
    have := len_twist_sup ⟨w, w'⟩ (sub_pos.2 n).le ⊥
    rw [len_of_le (le_sup_of_le_left (by grw [twist_le_iff, top] at bot; simpa [show -h + (H + -h) = H - 2 * h by ring] using bot))] at this
    simp at this; linarith
  have v0 : 0 ≤ v := (sum_nonneg fun _ _ => L.nonneg ..).trans (L.sum_le true)
  have mem (g) : L.value g ≤ L' := Finset.sup_le fun b _ =>
    (twist_le _ (sum_nonneg fun _ _ => mul_nonneg (L.nonneg ..) (by simp))).trans ((L.le ..).trans (le b))
  obtain ⟨σ, fixA', fixM, fixR, off⟩ := exists_move_off cT (cU.union cB) (disj.union_right dB) onT offM (fun a => On.mono (offR a) (by clear * -; grind))
    fun o : Option (Bool × Fin p) => move π (o.elim L' fun i => L.term i.1 (neighbourLattice₂ p Λ (some i.2)))
  simp only [← move_mul] at off
  obtain ⟨N, fam, val⟩ := exists_family L Λ θ0 fun b i => off (some (b, i))
  have near (g) (m : g ∈ line ρ Λ) (aff : Affine p g) : |jets g (move (σ * π) L') (N g ⊔ sub (perm π (R (Rows.slope g)))) / (r * ϱ 0) -
      tubeLen 𝒱 (fun z => perm γ (A z) ⊔ R (Rows.slope g)) L' (L.value g) g / (r * ϱ 0)| ≤ H * β₁ g := by
    have val := val g (Rows.mem_line.1 m).2 aff
    rw [← move_mul] at fixM
    have := compare (L := move (σ * π) L') g liesM (On.mono (offR (Rows.slope g)) (by clear * -; grind)) (Lies.mono (off none) (by simp))
      (Lies.mono (fam.lies g) (by simp)) H0 (by simpa only [← fixM, ← move_twist, move_le_move_iff]) (by simpa only [← fixM, ← move_twist, move_le_move_iff])
      (by simpa only [val, Set.mem_Icc, ← move_twist, move_le_move_iff] using ⟨ge g, mem g⟩)
    rw [Emb.rk_eq, rkR] at this
    rw [← sub_div, abs_div, abs_of_pos (mul_pos r0 ϱ0), div_le_iff₀ (mul_pos r0 ϱ0)]
    convert this using 3; refine Weight.congr _ fun q => ?_
    rw [← len_move (σ * π)]; simp only [Hom.map_sup, move_sub, perm_mul, fixA, fixA', fixR, val]
  have bound (g) : tubeLen 𝒱 (fun z => perm γ (A z) ⊔ R (Rows.slope g)) L' (L.value g) g / (r * ϱ 0) ∈ Set.Icc 0 (H + H * (r⁻¹ * |jets g (ball 0) (ball 1) - r|)) := by
    refine ⟨div_nonneg (Rows.tubeLen_mem 𝒱 _ g ⟨H, ge g⟩).1 (by positivity), ?_⟩
    grw [tubeLen_le onA (onR _) lat H0 (ge g), ← le_abs_self, rank, rkR]; simp only [excess_of_ge₂ le_top, Emb.rk_eq]; apply le_of_eq; field
  have good (g) (m : g ∈ {g ∈ line ρ Λ | β g < 1 ∧ c Λ < 1}) : g ∈ line ρ Λ ∧ Affine p g ∧ β₀ g < 1 := by
    have := s₀.nonneg g; rw [mem_filter, eq] at m; clear * - m this; grind
  obtain ⟨u, a, b⟩ : ∃ u : Lattices.Lat → ℝ,
      let W g := jets g (move (σ * π) L') (N g ⊔ sub (perm π (R (Rows.slope g)))) / (r * ϱ 0)
      let D := ((1 + η) * min (δ Λ) (12 * d / η) + (d - (1 + η) * D) + η * p * l + (1 + η) * v + 4 * p * θ) * #(line ρ Λ) / p ^ 2
      ∑ g ∈ line ρ Λ with β g < 1 ∧ c Λ < 1, max 0 (W g - u (neighbour p g)) ≤ D ∧ ∑ g ∈ line ρ Λ with β g < 1 ∧ c Λ < 1, max 0 (u (neighbour p g) - W g) ≤ D := by
    have δ0 := δ0 Λ
    obtain e | ⟨g, m⟩ := {g ∈ line ρ Λ | β g < 1 ∧ c Λ < 1}.eq_empty_or_nonempty
    · have := sub_pos.2 deg; simp only [e, sum_empty, and_self, exists_const]; positivity
    obtain ⟨m, -, lt⟩ := mem_filter.1 m
    obtain ⟨half, deg, low⟩ : 2 * lineMean ρ β Λ < 1 ∧ (12 * d / η)⁻¹ * δ Λ ≤ 1 ∧ altitude Λ ≤ s := by
      have a := (Rows.mem_line.1 m).2 ▸ sβ.lineMean.nonneg g; have b : 0 ≤ (12 * d / η)⁻¹ * δ Λ := by positivity
      rw [def_c] at lt; split at lt; exacts [⟨by linarith, by linarith, ‹_›⟩, by linarith]
    rw [inv_mul_le_one₀ (by positivity)] at deg
    rw [lineMean, ← mul_div_assoc, div_lt_one (mod_cast card_pos.2 ⟨g, m⟩)] at half
    have markov := sum_le_sum (s := line ρ Λ) (f := fun _ => 1) (g := fun g => β g + if β g < 1 ∧ c Λ < 1 then 1 else 0) fun g _ => by
      have := sβ.nonneg g; clear * - this lt; grind
    rw [sum_add_distrib, sum_boole, sum_const, nsmul_one] at markov
    have inv : 16 / p ≤ η := by rw [div_le_iff₀ p0]; linarith
    have total : (δ Λ + l + (v + p * θ)) * (1 + 16 / p) + 2 * (ϵ * (1 + H)) * p ^ 2 ≤
        (1 + η) * min (δ Λ) (12 * d / η) + (d - (1 + η) * D) + η * p * l + (1 + η) * v + 4 * p * θ := by
      grw [min_eq_left deg, inv, H2]; linear_combination tiny + l * (large + η1) + 22 * l0 + p * θ * η1 + 2 * p * θ0
    refine (exists_row_values (D := δ Λ + l + (v + p * θ)) (ϵ := ϵ * (1 + H)) (by linarith) (by positivity) (by positivity) good (by linarith) (even Λ low) fun μ μ' Ω sp sp' osc le => ?_).imp
      fun u h => ⟨h.1.le.trans (by gcongr ?_ * _ / _), h.2.le.trans (by gcongr ?_ * _ / _)⟩
    simp only [← mul_div_assoc, ← sum_div, ← sub_div, div_le_iff₀' (mul_pos r0 ϱ0)]; rw [← rkR 0]
    have pos : 0 ≤ 12 * d / η ∧ 0 ≤ p * h := by constructor <;> positivity
    refine jensen π big big low ⟨δ0, by linarith⟩ sp sp' osc le (fun a => On.mono (offR a) (by clear * -; grind))
      ⟨by positivity, by linear_combination v1 + (p : ℝ) * θ1 + pos.1⟩ H0 (.const (Lies.mono (off none) (by simp)) (by positivity)) (fam.anti (by simp)) fun g m => ?_
    obtain ⟨m, aff, -⟩ := good g (m.elim id id)
    refine ⟨by simpa using And.intro (lat.1.move (σ * π)) (lat.2.move (σ * π)), ?_⟩
    simpa only [val g (Rows.mem_line.1 m).2 aff, Set.mem_Icc, ← move_twist, move_le_move_iff] using ⟨ge g, mem g⟩
  simp only [rkR]
  have pos (g) := And.intro (And.intro (mul_nonneg H0 (s₁.nonneg g)) (mul_nonneg H0 (mul_nonneg (inv_pos.2 r0).le (sr.nonneg g))))
    (And.intro (mul_nonneg H0 (sβ.nonneg g)) (mul_nonneg H0 (sc.nonneg g)))
  refine regular_of (c := H) (filter_subset ..) (fun g m => (near g (good g m).1 (good g m).2.1).trans (by linarith only [pos g]))
    (fun g _ => ⟨(bound g).1, by linarith only [pos g, (bound g).2]⟩) H0 (fun g m n => ?_) a b
  have : 1 ≤ β g + c g := by
    have a := sβ.nonneg g; have b := sc.nonneg g; rw [(Rows.mem_line.1 m).2] at b ⊢; clear * - a b m n; grind
  constructor <;> linarith only [pos g, (bound g).2, mul_le_mul_of_nonneg_left this H0]

end RankTwoForms.Integers.Jensen
