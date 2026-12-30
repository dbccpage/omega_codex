import Gln.GaussianModel.Foundations.CurveSquare.WidthIndependence.Places
import Gln.GaussianModel.Foundations.CurveSquare.WidthIndependence.Points
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {X : L.Sub Unit} {ψ : Z → ℝ} {a c d d' m ε η : ℝ}

theorem Ample.ideal {A A' N P U : L.Sub Unit} (h : Ample G F.sites P N A (2 * η * ε)) (h' : Ample G F.sites P N A' (2 * η * ε))
    (p : On G.sites P) (d : Disjoint G.sites F.sites) (x : Neutral X) (l : A ≤ X) (u : Cut F U a) (z : X ⊓ U = ⊥) (t : U ⊔ N = ⊤)
    (e : 1 - rk N = ε) (hε : 0 < ε) (r : G.width * (1 - rk P) ≤ c + η) (k : ε * c ≤ height (lat N A)) (k' : ε * c ≤ height (lat N A')) :
    len (lat N A') (lat N A) ≤ 10 * η * ε ∧
      ∃ g, Sheaf.Apart (lat N A) (move g (lat N A)) ∧ ε * height (lat N A) - height (lat N A ⊔ move g (lat N A)) ≤ 5 * η * ε ^ 2 := by
  obtain ⟨g, f, o⟩ := exists_copy G.countable F.countable (F.countable.union G.countable) d
  rw [Set.disjoint_union_left] at o
  have gap {A'} (h' : Ample G F.sites P N A' (2 * η * ε)) (k : ε * c ≤ height (lat N A')) :
      ε * height (lat N A) - height (lat N A ⊔ move g (lat N A')) ≤ 5 * η * ε ^ 2 := by
    have := h.colength (h'.copy p f) p o.1 d o.2 x l u.const u.on_sites z t
    rw [← move_lat, height_move, Emb.rk_eq, e] at this
    linear_combination this + ε * k + ε ^ 2 * r
  have n := C.const_neutral h.const
  have i := lies_lat h.on_const h.on_bundle
  have j {A'} (h' : Ample G F.sites P N A' (2 * η * ε)) := Lies.compl (lies_lat (h'.copy p f).on_const (h'.copy p f).on_bundle) o.1
  refine ⟨le_of_mul_le_mul_left ?_ hε, g, by rw [move_lat]; exact Lies.apart_compl i (j h), gap h k⟩
  have := len_le_gaps (I := lat N A) (I' := lat _ (perm g A)) (J := lat _ (perm g A')) n ((neutral_perm g).2 n) le_sup_right le_sup_right le_sup_right
    h.sat (h.copy p f).sat h.on_const (On.compl (h.copy p f).on_const o.1) i (j h) (j h')
  rw [← move_lat, ← move_lat, len_move, height_move, Emb.rk_eq, e] at this
  linarith [gap h k, gap h' k']

variable [C.Wide]

theorem exists_cuts (f : C.Fin ψ) (p : 0 < a) (l : mass ψ + 2 * a ≤ F.width) : ∃ X X₁ X₂ U, Cut F X (mass ψ + 2 * a) ∧ Cut F X₁ (mass ψ + a) ∧
    Cut F X₂ (mass ψ + a) ∧ Cut F U (F.width - (mass ψ + a)) ∧ X₁ ⊓ U = ⊥ ∧ F.K ψ ⊓ X₁ ⊔ F.K ψ ⊓ X₂ = F.K ψ ⊓ X := by
  have div {c} (p : 0 < c) : ∃ J, C.degree J = c := by
    obtain ⟨α, ⟨n, e⟩, d⟩ := ((C.frequently_thin p).and_eventually (C.eventually_diagonal one_pos)).exists
    exact ⟨n • C.graph C.neBot.nonempty.some α, by simp [C.degree_graph _ d.thin.1, e]⟩
  obtain ⟨J, e⟩ := div p
  obtain ⟨J', e'⟩ := div (add_pos_of_nonneg_of_pos (mass_nonneg f.profile) p)
  have k : mass ψ + a ≤ mass ψ + 2 * a := by linarith
  have t {w} (l : w ≤ F.width) : Cut F (F.T w) w := ⟨0, w, l, by simp⟩
  have x : Cut F (F.van J ⊓ F.T (mass ψ + 2 * a)) (mass ψ + a) := ⟨J, _, l, rfl, by linarith⟩
  refine ⟨_, _, _, F.van J', t l, t (k.trans l), x, ⟨J', _, le_rfl, by simp [F.T_width, e']⟩,
    Cut.eq_bot ⟨J', _, k.trans l, inf_comm .., rfl⟩ (by linarith), F.eq_of_le (by have := F.T_mono k; order) ?_⟩
  have r := rk_sup_add_inf (F.K ψ ⊓ F.T (mass ψ + a)) (F.K ψ ⊓ (F.van J ⊓ F.T (mass ψ + 2 * a)))
  rw [← inf_inf_distrib_left, inf_left_comm (F.T _), inf_of_le_left (F.T_mono k)] at r
  linear_combination ((t l).kernel f (2 * a) (by positivity)).1 - ((t (k.trans l)).kernel f a p.le).1 - (x.kernel f a p.le).1 - F.width * r +
    (Cut.kernel ⟨J, _, k.trans l, rfl, rfl⟩ f 0 le_rfl (by linarith)).1

theorem Cut.sup_eq_top {N : L.Sub Unit} (h : Cut F N (F.width - m)) (r : F.width * rk (X ⊓ N) = F.width * rk X - m) : X ⊔ N = ⊤ :=
  F.eq_of_le le_top <| by
    rw [rk_top, Nat.card_unique, Nat.cast_one]
    linear_combination (le_max_left ..).trans h.rk_eq.ge + r - F.width * rk_sup_add_inf X N

theorem General.lattice {N} (g : General F N m X (mass ψ + a)) (t : General F N m ⊤ F.width) (f : C.Fin ψ) (p : 0 < a) (l : m ≤ a) (k : ℕ) :
    F.K ψ ⊓ X ⊔ N k = ⊤ ∧ F.width * height (lat (N k) (F.K ψ ⊓ X)) = m * comass ψ + energy C ψ a - energy C ψ (a - m) := by
  obtain ⟨r, h, -⟩ := g.cut.kernel f a p.le
  obtain ⟨r', h', -⟩ := (g.one k).kernel f (a - m) (sub_nonneg.2 l)
  refine ⟨(t.point k).sup_eq_top (by rw [inf_assoc, r, r']), ?_⟩
  rw [height_lat (C.const_neutral (t.point k).const) (Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const g.cut.const)), inf_assoc]
  linarith

theorem tangent_sub_le (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) (T' : Tangent (energy C ψ) (2 * a) d')
    (l : mass ψ + 2 * a ≤ F.width) {κ : ℝ} (hκ : 2 * F.width * κ = a) (hη : 0 < η) : κ * (d - d' - 12 * η) ≤ 5 * η := by
  have W := F.width_pos
  have μ := mass_nonneg f.profile
  obtain ⟨G, P, t, ht, o, alg, oP, lP, hP, rP, hG⟩ := exists_step f F p T hη
  have V := G.width_pos
  obtain ⟨X, X₁, X₂, U, x, x₁, x₂, u, z, s⟩ := exists_cuts f p l
  obtain ⟨τ, hτ, -, near⟩ := T'.near hη
  obtain ⟨δ, hδ, val⟩ := F.values alg (On.compl oP o) (η / F.width / G.width) (by positivity)
  obtain ⟨α, ⟨n, hn⟩, α₁, αδ, αt, ατ, αa⟩ := ((C.frequently_thin p).and_eventually <| (C.eventually_diagonal one_pos).and <|
    (C.eventually_diagonal hδ).and <| (C.eventually_mass_le ht).and <| (C.eventually_mass_le hτ).and (C.eventually_mass_le p)).exists
  have top : Cut F ⊤ F.width := ⟨0, _, le_rfl, by simp [F.T_width]⟩
  obtain ⟨y, top, x, x₁, x₂, u, hy⟩ := ((top.general α₁.1).and <| (x.general α₁.1).and <| (x₁.general α₁.1).and <| (x₂.general α₁.1).and <|
    (u.general α₁.1).and (eventually_value (F := F) alg oP α₁.1.1)).exists
  generalize point F α y = N at *
  have m := α₁.mass_pos
  obtain ⟨ε, hε, e⟩ : ∃ ε > 0, mass α = F.width * ε := ⟨mass α / F.width, by positivity, by field_simp⟩
  have neutral k := C.const_neutral (top.point k).const
  have bdl {X w} (x : General F N (mass α) X w) := Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const x.cut.const)
  have κ₀ : 0 < κ := by nlinarith only [hκ, p, W]
  have few := tendsto_zeros (A := F.K ψ ⊓ X₁) (n := ⌈1 / ε⌉₊) (t := κ * ε) neutral
    (fun s h => by simpa using (top s).eq_bot (by rw [h, e]; linear_combination F.width * (div_le_iff₀ hε).1 (Nat.le_ceil (1 / ε))))
    (lt_of_mul_lt_mul_left (by
      have := (lt_div_iff₀ hε).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := 1 / ε) (by positivity)))
      have h : F.width * ε ≤ F.width := by linarith
      linear_combination F.width * κ * this + κ * h + hκ - (x₁.cut.kernel f a p.le).1) W.le)
    (sheaf (F.K ψ ⊓ X₁) ⊔ sheaf (F.K ψ ⊓ X₂))
  obtain ⟨k, h₁, h₂, few⟩ := ((x₁.eventually_h1 top f m hn hG).and <| (x₂.eventually_h1 top f m hn hG).and (few.eventually_le_const (mul_pos hη hε))).exists
  obtain ⟨Q, oQ, rQ, hQ⟩ := hy k
  rw [← rQ] at hP rP
  have r : 1 - rk (N k) = ε := mul_left_cancel₀ W.ne' (by linarith [(top.point k).rk_eq.trans (max_eq_left (by linarith))])
  have ample {X} (x : General F N (mass α) X (mass ψ + a)) (h : F.width * h1 (F.K ψ ⊓ X ⊓ N k) (F.K ψ ⊓ X) (G.width / 2) ≤ η * mass α) :
      Ample G F.sites Q (N k) (F.K ψ ⊓ X) (2 * η * ε) := by
    refine ⟨(top.point k).const, (top.point k).on_sites, Class.inf _ (F.reg_K ψ) (C.const_reg x.cut.const), bdl x, Class.inf _ (F.on_K ψ) x.cut.on_sites,
      (x.lattice top f p αa k).1, le_of_mul_le_mul_left ?_ W⟩
    have := (x.excess_value_le₂ top f o ⟨C.alg_reg alg, On.compl oP o⟩ lP oQ (hP _ αt) k).trans (hQ.trans_le (val α αδ.1))
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    linear_combination this + h + 2 * η * e
  have col {X} (x : General F N (mass α) X (mass ψ + a)) : ε * (comass ψ + d) ≤ height (lat (N k) (F.K ψ ⊓ X)) :=
    le_of_mul_le_mul_left (by linear_combination T.le (sub_nonneg.2 αa) - (x.lattice top f p αa k).2 - (comass ψ + d) * e) W
  have col' : height (lat (N k) (F.K ψ ⊓ X)) ≤ ε * (comass ψ + d' + η) :=
    le_of_mul_le_mul_left (by linear_combination near _ m ατ + (x.lattice top f (by positivity) (by linarith) k).2 + (comass ψ + d' + η) * e) W
  obtain ⟨close, g, apart, gap⟩ := (ample x₁ h₁).ideal (ample x₂ h₂) oQ o.symm (C.const_neutral x₁.cut.const) inf_le_right u.cut z
    ((top.point k).sup_eq_top (by rw [u.cut.rk_eq, (u.one k).rk_eq, max_eq_left, max_eq_left] <;> linarith)) r hε rP (col x₁) (col x₂)
  have h := len_le_zeros (t := κ * ε) (neutral k) (bdl x₁) (ample x₁ h₁).span (le_sup_left (b := sheaf (F.K ψ ⊓ X₂))) apart (by positivity)
    (r ▸ mul_le_of_le_one_left (r ▸ hε.le) (by nlinarith only [hκ, l, μ, W]))
  rw [Hom.map_sup, sat_sheaf (bdl x₁), sat_sheaf (bdl x₂), s, r, sup_sup_distrib_right, sup_comm, ← lat, ← lat] at h
  rw [len] at close
  refine le_of_mul_le_mul_left ?_ (pow_pos hε 2)
  linear_combination h + gap + κ * ε * (few + close + col' + col x₁)

theorem tangent_le (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) (T' : Tangent (energy C ψ) (2 * a) d') : d ≤ d' := by
  obtain ⟨F, l⟩ := C.exists_wide (mass ψ + 2 * a)
  have := F.width_pos
  obtain ⟨κ, hκ, e⟩ : ∃ κ > 0, 2 * F.width * κ = a := ⟨a / (2 * F.width), by positivity, by field_simp⟩
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun δ hδ => ?_) hκ
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, (12 * κ + 5) * η = δ := ⟨δ / (12 * κ + 5), by positivity, by field_simp⟩
  linarith [tangent_sub_le f p T T' l e hη]

theorem tangent_nonpos (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) : d ≤ 0 := by
  have h (n : ℕ) : 2 ^ n * (a * d) ≤ C.E ψ - energy C ψ 0 := by
    induction n generalizing a d with
    | zero => linarith [T.le le_rfl, le_of_tendsto (tendsto_energy f p.le) ((eventually_ge_atTop 0).mono fun _ => f.defect_le p.le)]
    | succ n ih =>
      obtain ⟨d', T'⟩ := exists_tangent (concave_energy f) (mul_pos two_pos p)
      linear_combination ih (mul_pos two_pos p) T' + 2 ^ n * 2 * a * tangent_le f p T T'
  by_contra! hd
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt ((C.E ψ - energy C ψ 0) / (a * d)) one_lt_two
  exact (h n).not_gt ((div_lt_iff₀ (by positivity)).1 k)

instance instFlat : C.Flat where
  out {ψ a} f p := by
    have t := tendsto_energy f p.le
    obtain ⟨d, T⟩ := exists_tangent (concave_energy f) p
    convert t
    refine (C.E_le fun b hb v hv => ?_).antisymm (le_of_tendsto t ((eventually_ge_atTop 0).mono fun _ => f.defect_le p.le))
    have q : 0 ≤ a + b := by positivity
    linear_combination T.le q + b * tangent_nonpos f p T +
      ge_of_tendsto (tendsto_energy f q) ((eventually_ge_atTop v).mono fun _ => C.defect_mono f.1 hb hv (by linarith))

end GaussianFoundations.Rules.Flatness
