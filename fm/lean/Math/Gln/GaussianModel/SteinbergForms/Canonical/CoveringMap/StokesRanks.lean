import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ModuleCopies
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.NearbyLattices
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Annulus
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixRanks

noncomputable section
namespace SteinbergForms.Filling.Annulus
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting Finset
open SteinbergRankThree (Bop)
open Divisor (deg std primitive_standard)
open Filling.Stokes.Ring (ofBlock)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {ε η θ : ℝ}

theorem Near.mono {a i X δ} (h : 𝒜.Near a i X θ η) (p : 0 ≤ θ) (l : η ≤ δ) : 𝒜.Near a i X θ δ := le_trans h (by have := (Y i).unit_pos; gcongr)

theorem Near.abs_le {a i X} (h : 𝒜.Near a i X θ η) (p : 0 ≤ θ) : |𝒜.len a i θ - θ * (rk X / (Y i).unit)| ≤ η * θ := by
  have u := (Y i).unit_pos
  have m : (𝒜.map a i).act (ball 0) ≤ ball 0 := Filling.Stokes.act_map_le 𝒜 a i
  rw [len, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos u, div_le_iff₀ u, ← len_lat_ball X p, _root_.abs_le]
  unfold Near at h
  generalize (𝒜.map a i).act (ball 0) = M at *
  have x := len_sup_eq M (lat X) (ball θ); have y := len_sup_eq (lat X) M (ball θ)
  rw [sup_comm] at y
  constructor <;> linarith [len_nonneg M (lat X ⊔ ball θ), len_nonneg (lat X) (M ⊔ ball θ)]

theorem DeepStokes.abs_rk_sub_le (h : 𝒜.DeepStokes) (pos : 0 < ε) : ∃ η > 0, ∀ (a : 𝒜.Matrix) (e : ℕ → _root_.Matrix a.ι a.κ 𝒜.B) (m : ∀ θ i j, e θ i j ∈ 𝒜.sec (a.target i - a.source j))
    (X : ∀ i, (K i).Sub (Σ k, Fin ((Y i).dim (a.target k)))), ∀ v > 0, a.size ≤ v → (∀ i, ∀ᶠ θ : ℕ in atTop, 𝒜.Near { a with entry := e θ, mem := m θ } i (X i) θ (η * v)) →
      |rk (X 0) / (Y 0).unit - rk (X 1) / (Y 1).unit| ≤ ε * v := by
  obtain ⟨ε, rfl⟩ : ∃ δ, 6 * δ = ε := ⟨ε / 6, by ring⟩
  replace pos : 0 < ε := by linarith
  obtain ⟨η, pη, h⟩ := h Unit ε pos
  refine ⟨min η ε, lt_min pη pos, fun a e mem X v pv size near => ?_⟩
  replace near := eventually_all.2 near
  obtain ⟨θ, pθ, first⟩ := ((eventually_gt_atTop 0).and near).exists
  let b : 𝒜.Matrix := { a with entry := e θ, mem := mem θ }
  obtain ⟨L, h, last⟩ := ((h θ (by positivity) {b} (by simp) (ε * v * θ) (by positivity)).and ((tendsto_id.atTop_mul_const' pθ).eventually near)).exists
  let c : 𝒜.Pair := ⟨b, a.κ, a.source, e (L * θ), a.source_primitive, mem _⟩
  obtain ⟨Q, m, rfl, k, l⟩ := h (fun _ => c) v pv fun _ => ⟨rfl, size, size, fun i => ⟨X i, (first i).mono (by positivity) (by grw [min_le_left]),
    Nat.cast_mul (α := ℝ) .. ▸ (last i).mono (by positivity) (by grw [min_le_left])⟩⟩
  have total : Q.len c.deep 0 0 Q.steps = Q.len c.deep 1 0 Q.steps := by simp only [Stokes.Ring.Module.len, Q.top, Q.bot]
  have low (p) : ∑ j ∈ range Q.steps, Q.len b p j (j + 1) ≤ Q.len c.deep p 0 Q.steps + ε * v * θ * (Q.steps * m) := by
    grw [← (l p ()).2, Q.len_eq c.deep k.twist_le p Q.steps, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have w := Q.within c.deep k.twist_le p (j + 1)
    have w' := (b.image_mono Q.value fun D _ => Q.antitone p j.zero_le D).trans_within (Q.within b k.twist_le p (j + 1))
    have key {X Z F G : Q.K.Mod a.ι} (x : X ≤ F) (g : G ≤ F) (w : Z ≲ G) (w' : X ≲ G) : ValuedField.len X G ≤ ValuedField.len (Z ⊓ F) G + ValuedField.len X (Z ⊔ G) := by
      have e : ValuedField.len X (Z ⊓ F ⊔ G) = ValuedField.len X (Z ⊔ G) := by
        rw [← len_inf', ← len_inf' X (Z ⊔ G), sup_comm, ← sup_inf_assoc_of_le _ g, sup_comm, inf_assoc, inf_eq_right.2 x]
      linarith [len_sup_eq X (Z ⊓ F) G, len_mono_left (le_sup_left : X ≤ X ⊔ Z ⊓ F) G]
    exact key (b.image_le_goal _ (Q.act_le p j)) (b.goal_mono fun D _ => Q.antitone p j.le_succ D) w w'
  have u (p) := abs_le.1 ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => k.near p j (mem_range.1 m) b rfl))
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at u
  have q := mul_pos (Nat.cast_pos.2 k.steps_pos) k.mass_pos
  have : |𝒜.len b 0 θ - 𝒜.len b 1 θ| ≤ 4 * ε * v * θ := by
    rw [abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ q <;> linarith [u 0, u 1, low 0, low 1, (l 0 ()).1, (l 1 ()).1]
  have z (i) := abs_le.1 (((first i).mono (δ := ε * v) (by positivity) (by grw [min_le_right])).abs_le (by positivity))
  rw [abs_le] at this ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pθ) <;> linarith [z 0, z 1]

variable {α : Type} [Fintype α]

abbrev line {D : α → _} {E} {f : α → 𝒜.B} (m : ∀ k, f k ∈ 𝒜.degrees.hom (D k) E) : 𝒜.Matrix := ofBlock ⟨D, fun _ : Unit => E, fun k _ => f k, fun k _ => m k⟩

seal Finset.sup

theorem near_line {D : α → _} {E} {f : α → 𝒜.B} (m : ∀ k, f k ∈ 𝒜.degrees.hom (D k) E) {i X} (p : 0 ≤ θ) (l : X ≤ (Y i).frame E)
    (h : apart ((univ.sup fun k => ((Y i).act (D k) E (𝒜.res i (f k))).act (lat ((Y i).frame (D k)))) ⊔ twist θ (lat ((Y i).frame E)))
      (lat X ⊔ twist θ (lat ((Y i).frame E))) ≤ θ * ((Y i).unit * η)) : 𝒜.Near (line m) i (.sigma fun _ => X) θ η := by
  classical
  have e : (𝒜.map (line m) i).act (ball 0) = .sigma fun _ => univ.sup fun k => ((Y i).act (D k) E (𝒜.res i (f k))).act (lat ((Y i).frame (D k))) := by
    rw [act_ofBlock]; ext
    exact mem_image_blockMap.trans (.trans (by simp only [Unique.forall_iff]) (Lin.Sub.mem_sigma.trans (Unique.forall_iff.trans mem_sup_image)).symm)
  have k {M} (N) (l : M ≤ lat ((Y i).frame E)) : ValuedField.len (.sigma fun _ : Unit => M) ((Lin.Sub.sigma fun _ => N) ⊔ ball θ) ≤
      ValuedField.len (M ⊔ twist θ (lat ((Y i).frame E))) (N ⊔ twist θ (lat ((Y i).frame E))) := by
    rw [← sigma_ball, ← sigma_sup, len_sigma _ _ fun _ => l.trans_within (by within), Fintype.sum_unique, len_sup_of_le le_sup_right]
    exact len_mono_right _ (sup_le_sup_left ((twist_lat ..).trans_le (by simp [abs_of_nonneg p])) _) (l.trans_within ⟨_, le_sup_right⟩)
  rw [Near, e, show lat (.sigma fun _ : Unit => X) = .sigma fun _ => lat X by rw [lat, hom_sigma, ← sigma_ball]; ext; simp [lat, forall_and, -sigma_ball]]
  exact (add_le_add (k _ (by exact Finset.sup_le fun k _ => (𝒜.lattice i).stable.image_le (m k))) (k _ (lat_mono l))).trans (h.trans_eq (by ring))

variable [n.AtLeastTwo]

theorem DeepStokes.abs_row_le (h : 𝒜.DeepStokes) (pos : 0 < ε) : ∃ η > 0, ∀ {ι : Type} [Fintype ι] {C F E} {g : ι → 𝒜.B} {c : ∀ i, (Y i).Pt → Bop (K i)} {V : ∀ i, (Y i).Pt → (K i).Sub Unit} {v},
    C ∈ (std n).range → F ∈ (std n).range → E ∈ (std n).range →
    (∀ e, g e ∈ 𝒜.sec (E - C)) → (∀ i, (Y i).Acts F E (c i) ∧ ((Y i).gauss.mean fun y => dist (Bop.val (c i y)).range (V i y)) ≤ η) →
    (∀ᶠ θ : ℕ in atTop, ∃ a ∈ 𝒜.sec (E - F), ∀ i, ((Y i).gauss.mean fun y => ValuedField.len ((𝒜.res i a y).lattice ⊓ ball 0) (lat (V i y) ⊔ ball θ) +
      ValuedField.len (lat (V i y)) ((𝒜.res i a y).lattice ⊓ ball 0 ⊔ ball θ)) ≤ η * θ) → deg F ≤ deg E → 0 < v →
    F.volume + Fintype.card ι * C.volume + E.volume ≤ v → E.volume - F.volume ≤ η * v →
      letI x (i) := rk (((Y i).act F E (c i)).range ⊔ univ.sup fun e => ((Y i).act C E (𝒜.res i (g e))).image ((Y i).frame C)) / (Y i).unit
      |x 0 - x 1| ≤ ε * v := by
  obtain ⟨η, pη, h⟩ := h.abs_rk_sub_le pos
  obtain ⟨η, rfl⟩ : ∃ δ, 5 * δ = η := ⟨η / 5, by ring⟩
  replace pη : 0 < η := by linarith
  refine ⟨η, pη, ?_⟩
  rintro ι _ _ _ _ g c V v ⟨C, rfl⟩ ⟨F, rfl⟩ ⟨E, rfl⟩ mg pc forms le pv size gap
  obtain ⟨a, forms⟩ := Eventually.choice (r := fun θ (a : 𝒜.sec (std n E - std n F)) => _) (forms.mono fun _ h => Subtype.exists'.1 (bex_def.2 h))
  have m (θ) (j : Option ι) : j.elim (a θ).1 g ∈ 𝒜.degrees.hom ⟨_, primitive_standard (j.elim F fun _ => C)⟩ ⟨_, primitive_standard E⟩ := j.rec (a θ).2 mg
  suffices key : _ by
    simpa using h (line (m 0)) (fun θ => .of fun _ j => j.elim (a θ).1 g) (fun θ _ => m θ) (fun i => .sigma fun _ : Unit =>
      ((Y i).act (std n F) (std n E) (c i)).range ⊔ univ.sup fun e => ((Y i).act _ _ (𝒜.res i (g e))).image ((Y i).frame (std n C))) v pv
      (by simpa [Stokes.Ring.Matrix.size] using size) key
  intro i
  have pu := (Y i).unit_pos
  have sup {L : Type} [SemilatticeSup L] [OrderBot L] (f : Option ι → L) : univ.sup f = f none ⊔ univ.sup fun e => f (some e) := eq_of_forall_ge_iff (by simp [Option.forall])
  have into {D s} (m : s ∈ 𝒜.sec (std n E - std n D)) : ((Y i).act (std n D) (std n E) (𝒜.res i s)).act (lat ((Y i).frame _)) ≤ lat ((Y i).frame _) :=
    (𝒜.lattice i).stable.image_le (a := ⟨_, primitive_standard D⟩) (b := ⟨_, primitive_standard E⟩) m
  filter_upwards [forms, tendsto_natCast_atTop_atTop.eventually (eventually_apart_sup ((pc i).1.image_le ⊤)
    (Finset.sup_le (s := univ) fun e _ => into (mg e)) (δ := (Y i).unit * η * v) (by positivity))] with θ near add
  refine near_line (i := i) (X := ((Y i).act (std n F) (std n E) (c i)).range ⊔ univ.sup fun e => ((Y i).act _ _ (𝒜.res i (g e))).image ((Y i).frame (std n C)))
    (m θ) θ.cast_nonneg ?_ ?_
  · exact sup_le ((pc i).1.image_le _) (Finset.sup_le fun e _ => (𝒜.acts i (m 0 (some e))).image_le _)
  have := Fibre.apart_le (ε := η) θ.cast_nonneg ((Y i).height_standard F) ((Y i).height_standard E)
    (𝒜.res_mem i ((primitive_standard _).diff (primitive_standard _)) (a θ).2) (𝒜.off_res i _) (pc i).1
    (by simp only [(Y i).rk_frame]; exact mul_le_mul_of_nonneg_left (Divisor.volume_le le) pu.le) (pc i).2 (near i)
  replace add := (add _ (into (a θ).2)).trans (add_le_add this le_rfl)
  simp only [GaussianFoundations.Hom.map_finsetSup, span_act, span_lat] at add
  rw [sup]
  refine le_trans add ?_
  have : (std n E).volume ≤ v := le_trans (le_add_of_nonneg_left (by have := (std n F).volume_nonneg; have := (std n C).volume_nonneg; positivity)) size
  simp only [(Y i).rk_frame]; linear_combination 2 * θ * (Y i).unit * (η * this + gap)

end SteinbergForms.Filling.Annulus
