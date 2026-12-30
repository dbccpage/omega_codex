import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Proportions

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] {P : Type} {U : Set Site} {X T : Frame K P} {V : Space K P} {l : Filter (Samp K P × ℝ)} {p : Frame K P → Prop}

namespace Frame.Valid
variable (x : X.Valid)
include x

theorem unit_pos : 0 < X.κ * X.rank := mul_pos x.κ_pos x.rank_pos

protected theorem smul (v : V.Valid) (d : Disjoint V.sites X.sites) : (V • X).Valid := ⟨v.mul x.1 d, x.κ_pos⟩

theorem mean_rank (w : Weight P) [w.IsMean] : w X.toSample₂.rank = X.rank := by simp [x.rank_toSample]

end Frame.Valid

theorem eventually_copies : (∀ᶠ X in copies l, p X) ↔ ∀ᶠ y in l, ∀ X : Frame K P, X.pair = y → X.Valid → p X := by
  rw [copies, eventually_inf_principal, eventually_comap]; rfl

theorem eventually_valid : ∀ᶠ X in copies l, X.Valid := eventually_copies.2 (.of_forall fun _ _ _ => id)

theorem tendsto_pair : Tendsto Frame.pair (copies l) l := tendsto_inf_left tendsto_comap

theorem eventually_all (h : ∀ᶠ X in copies l, p X) : ∀ᶠ X in copies l, ∀ X' : Frame K P, X'.pair = X.pair → X'.Valid → p X' :=
  tendsto_pair.eventually (eventually_copies.1 h)

theorem exists_off [(copies l).NeBot] (h : ∀ᶠ X in copies l, p X) (c : U.Countable) : ∃ X, X.Valid ∧ Disjoint U X.sites ∧ p X := by
  obtain ⟨X, h, x⟩ := ((eventually_all h).and eventually_valid).exists
  obtain ⟨N, n, d, -, e⟩ := Space.exists_off (congrFun x.rank_toSample) x.rank_pos c
  exact ⟨⟨N, X.κ⟩, ⟨n, x.κ_pos⟩, d, h _ (by simp [Frame.pair, e]) ⟨n, x.κ_pos⟩⟩

variable [ValuedField K] {𝓢 : Surface K P} {a b a' b' c c' k k' ε ε' H : ℝ} {m m' : Level} {τ : Kind} {J R Y Y' Z Z' : K.Mod Unit}

namespace Frame
namespace Valid
variable (x : X.Valid)
include x

theorem len_nonneg (Y Z) : 0 ≤ X.len Y Z := div_nonneg (ValuedField.len_nonneg ..) x.unit_pos.le

theorem len_eq (Y Z) : ValuedField.len Y Z = X.κ * X.rank * X.len Y Z := (mul_div_cancel₀ _ x.unit_pos.ne').symm

theorem len_mono (i : Y ≤ Y') (j : Z' ≤ Z) (w : Y' ≲ Z' := by within) : X.len Y Z ≤ X.len Y' Z' :=
  div_le_div_of_nonneg_right (ValuedField.len_mono i j w) x.unit_pos.le

theorem len_triangle (Y J Z) (w : Y ≲ J := by within) (w' : J ≲ Z := by within) : X.len Y Z ≤ X.len Y J + X.len J Z :=
  (div_le_div_of_nonneg_right (ValuedField.len_triangle Y J Z w w') x.unit_pos.le).trans (add_div ..).le

theorem len_sup_add (j : J ≤ Z) (i : Y ≤ Z) (w : Z ≲ Y) : X.len Z (J ⊔ Y) + X.len J Y = X.len Z Y := by
  simp only [Frame.len]; rw [← add_div, ← len_add le_sup_right (sup_le j i) w, len_sup]

theorem len_submodular (J Y Z) (w : J ≲ Y ⊓ Z := by within) : X.len J (Y ⊔ Z) + X.len J (Y ⊓ Z) ≤ X.len J Y + X.len J Z := by
  simpa only [add_div, Frame.len] using div_le_div_of_nonneg_right (len_submodular_right J Y Z w) x.unit_pos.le

theorem share_submodular (v : Weight P) (e Y Z) (w : Y ⊔ Z ≲ X.lat := by within) (b : Bdd e := by fun_prop) :
    X.share v e (Y ⊔ Z) + X.share v e (Y ⊓ Z) ≤ X.share v e Y + X.share v e Z := by
  simpa only [add_div, Space.share] using div_le_div_of_nonneg_right (v.lenShare_submodular (X.vanish e) Y Z (.vanish b w)) x.rank_pos.le

variable (𝓢)

theorem defect_nonneg (m k Y) (w : Y ≲ X.lat := by within) : 0 ≤ X.defect 𝓢 m k Y := add_nonneg (x.share_nonneg _ _ _ w) (x.share_nonneg _ _ _ w)

theorem points_le (m : Level) (k Y) (w : Y ≲ X.lat := by within) : X.share 𝓢.w (fun z => m (𝓢.plane z)) Y ≤ X.defect 𝓢 m k Y :=
  le_add_of_nonneg_right (x.share_nonneg _ _ _ w)

theorem gauss_le (m k Y) (w : Y ≲ X.lat := by within) : X.share 𝓢.g (fun _ => k) Y ≤ X.defect 𝓢 m k Y := le_add_of_nonneg_left (x.share_nonneg _ _ _ w)

theorem defect_mono (i : Y ≤ Z) (h : m ≤ m') (h' : k ≤ k') (w : Z ≲ X.lat := by within) : X.defect 𝓢 m k Y ≤ X.defect 𝓢 m' k' Z :=
  add_le_add (x.share_mono _ i (fun _ => h _) w) (x.share_mono _ i (fun _ => h') w)

theorem defect_sup_le (m k Y Z) (w : Y ⊔ Z ≲ X.lat := by within) : X.defect 𝓢 m k (Y ⊔ Z) ≤ X.defect 𝓢 m k Y + X.defect 𝓢 m k Z :=
  (add_le_add (x.share_sup_le _ _ Y Z w) (x.share_sup_le _ _ Y Z w)).trans (add_add_add_comm ..).le

theorem exists_copy (Y) (c : U.Countable) : ∃ (X' : Frame K P) (Y' : _), X'.Valid ∧ X'.pair = X.pair ∧ Disjoint U X'.sites ∧ Lies X'.sites Y' ∧
    (Y ≤ X.lat → Y' ≤ X'.lat) ∧ (X.lat ≲ Y → X'.lat ≲ Y') ∧ X'.len X'.lat Y' = X.len X.lat Y ∧ ∀ v e, X'.share v e Y' = X.share v e Y := by
  obtain ⟨S, s, y⟩ := exists_lies Y
  obtain ⟨g, d⟩ := Site.exists_disjoint (x.countable.union s) c
  have := x.hasLim
  have e : lat (perm g X.source) = move g X.lat := by simp
  refine ⟨⟨⟨g '' (X.sites ∪ S), perm g X.source, fun z => perm g (X.kernel z), X.rank⟩, X.κ⟩, move g Y,
    ⟨⟨(x.countable.union s).image g, On.image (On.inl x.source_on) g, fun z => On.image (On.inl (x.kernel_on z)) g, by simpa using x.rank_eq, x.rank_pos⟩, x.κ_pos⟩,
    by simp [pair, Space.toSample₂], d, Lies.image (Lies.inr y) g, ?_⟩
  simp only [Frame.len, Space.share, Space.vanish, Space.lat, e, len_move, true_and]
  refine ⟨(move g).mono, fun w => w.move g, fun v e => ?_⟩
  rw [← v.lenShare_move g _ Y]; simp only [move_vanish]

end Valid

theorem Holds.mono (h : X.Holds 𝓢 m k c ε Y) (l : ε ≤ ε') (o : c + ε ≤ c' + ε' := by linarith) : X.Holds 𝓢 m k c' ε' Y :=
  ⟨h.le, h.within, h.defect.trans l, h.len.trans o⟩

theorem Holds.lower (h : X.Holds 𝓢 m' k' c ε Y) (x : X.Valid) (i : m ≤ m') (j : k ≤ k') : X.Holds 𝓢 m k c ε Y :=
  ⟨h.le, h.within, (x.defect_mono 𝓢 le_rfl i j (by within [h.le])).trans h.defect, h.len⟩

end Frame

theorem Kind.Valid.raise (h : τ.Valid) {θ : ℝ} (p : 0 ≤ θ) : (τ.raise θ).Valid := ⟨h.a, h.b, h.m, add_nonneg h.k p⟩

theorem Kind.Valid.add {σ : Kind} (h : τ.Valid) (h' : σ.Valid) : (τ + σ).Valid :=
  ⟨add_pos h.a h'.a, add_pos h.b h'.b, fun Λ => add_nonneg (h.m Λ) (h'.m Λ), add_nonneg h.k h'.k⟩

theorem exists_height (m : Level) (k : ℝ) : ∃ H > (0 : ℝ), m ≤ H ∧ k ≤ H :=
  m.exists_forall_le.elim fun C h => ⟨max 1 (max C k), by positivity, fun Λ => (h Λ).trans (by simp), by simp⟩

namespace Frames
variable (𝓕 : Frames 𝓢)

def pairs (a b : ℝ) : Filter (Frame K P × Frame K P) :=
  ((𝓝[>] 0).bind fun ζ => (𝓕.frames a b).curry (𝓕.frames ζ ζ)) ⊓ 𝓟 {y | Disjoint y.1.sites y.2.sites}

theorem eventually_pairs {q : Frame K P × Frame K P → Prop} : (∀ᶠ y in 𝓕.pairs a b, q y) ↔
    ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in 𝓕.frames a b, ∀ᶠ T in 𝓕.frames ζ ζ, Disjoint X.sites T.sites → q (X, T) := by
  simp only [pairs, eventually_inf_principal (f := Filter.bind _ _), eventually_bind, eventually_curry_iff]; rfl

theorem eventually_fst (h : ∀ᶠ X in 𝓕.frames a b, p X) : ∀ᶠ y in 𝓕.pairs a b, p y.1 :=
  𝓕.eventually_pairs.2 <| .of_forall fun _ => h.mono fun _ h => .of_forall fun _ _ => h

theorem valid_pairs (a b : ℝ) : ∀ᶠ y in 𝓕.pairs a b, y.1.Valid ∧ y.2.Valid ∧ Disjoint y.1.sites y.2.sites :=
  𝓕.eventually_pairs.2 <| .of_forall fun _ => eventually_valid.mono fun _ x => eventually_valid.mono fun _ t d => ⟨x, t, d⟩

variable (pa : 0 < a) (pb : 0 < b)
include pa pb

theorem exists_isFrame : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X : I → Frame K P), (∀ i, (X i).Valid) ∧
    Tendsto X 𝒰 (𝓕.frames a b) ∧ 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b := by
  obtain ⟨I, 𝒰, u, X, κ, t, f⟩ := 𝓕.isFrame pa pb
  choose N n _ _ e using fun i => Space.exists_off (f.flat.rank_eq i) (f.flat.rank_pos i) Set.countable_empty
  have v (i) : Frame.Valid ⟨N i, κ i⟩ := ⟨n i, f.flat.unit_pos i⟩
  exact ⟨I, 𝒰, u, _, v, tendsto_inf.2 ⟨tendsto_comap_iff.2 (t.congr fun i => by simp [Frame.pair, e]), tendsto_principal.2 (.of_forall v)⟩, by simpa only [e]⟩

theorem neBot_frames : (𝓕.frames a b).NeBot := by obtain ⟨_, _, _, _, _, t, _⟩ := 𝓕.exists_isFrame pa pb; exact t.neBot

theorem eventually_mul (pa' : 0 < a') (pb' : 0 < b') (h : ∀ᶠ Z in 𝓕.frames (a + a') (b + b'), p Z) :
    ∀ᶠ X in 𝓕.frames a b, ∀ᶠ T in 𝓕.frames a' b', Disjoint X.sites T.sites → p (X.toSpace • T) := by
  filter_upwards [tendsto_pair.eventually (eventually_curry_iff.1 ((𝓕.mul pa pb pa' pb').eventually (eventually_copies.1 h))), eventually_valid] with X h x
  filter_upwards [tendsto_pair.eventually h, eventually_valid] with T h t d
  exact h _ (Prod.ext (Space.toSample_mul x.1 t.1 d) rfl) (t.smul x.1 d)

theorem eventually_base (h : ∀ᶠ Z in 𝓕.frames a b, p Z) : ∀ᶠ y in 𝓕.pairs a b, p (y.1.toSpace • y.2) := 𝓕.eventually_pairs.2 <| by
  filter_upwards [eventually_bind.1 ((eventually_copies.1 h).filter_mono (𝓕.closed pa pb)), self_mem_nhdsWithin] with ζ h p
  exact 𝓕.eventually_mul pa pb p p (eventually_copies.2 h)

theorem keeps_points {t} (m : Level) (o : t ∈ Set.Ioo 0 1) (e : 0 < ε) : ∀ᶠ y in 𝓕.pairs a b, y.2.Keeps y.1 𝓢.w (fun z => m (𝓢.plane z)) t ε :=
  𝓕.eventually_pairs.2 <| (𝓕.points m pa pb o e).mono fun _ h => h.mono fun _ h => h.mono fun _ h _ => h

theorem keeps_gauss {t} (k : ℝ) (o : t ∈ Set.Ioo 0 1) (e : 0 < ε) (v : V.Valid) (h : 𝓕.Pad V.toSample₂) :
    ∀ᶠ y in 𝓕.pairs a b, Disjoint V.sites y.1.sites → y.2.Keeps (V • y.1) 𝓢.g (fun _ => k) t ε :=
  𝓕.eventually_pairs.2 <| (𝓕.gauss k pa pb o e v h).mono fun _ h => h.mono fun _ h => h.mono fun _ h _ => h

theorem exists_relations (p : 0 ≤ H) (e : 0 < ε) : ∀ᶠ X in 𝓕.frames a b, ∃ R, Lies X.sites R ∧ X.Holds 𝓢 H H (a * b * H) ε R := by
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt e H
  have Λ0 : 0 < (a * b + η) / η := by positivity
  filter_upwards [tendsto_pair.eventually (𝓕.hull_le pa pb Λ0 η0), eventually_valid] with X h x
  have := x.hasLim; have κ := x.κ_pos; have r := x.rank_pos
  let R := (𝓢.w + 𝓢.g).minimiser ((a * b + η) / η * X.κ) X.source X.kernel
  have o : On X.sites R := Weight.on_minimiser _ _ x.source_on x.kernel_on
  have m : (𝓢.w + 𝓢.g).IsMinimiser _ _ _ R := Weight.isMinimiser ..
  rw [Frame.pair, x.mean_rank, Space.toSample₂, Samp.hull_sampled .., ← m.eq] at h
  have small : 𝓢.w.share X.kernel R / X.rank + 𝓢.g.share X.kernel R / X.rank ≤ η := by
    rw [← add_div, div_le_iff₀ r]
    refine le_of_mul_le_mul_left (((le_add_of_nonneg_left (exc_nonneg ..)).trans h).trans (le_of_eq ?_)) (mul_pos Λ0 κ); field_simp
  have big := (le_add_of_nonneg_right (mul_nonneg (mul_pos Λ0 κ).le (Weight.share_nonneg ..))).trans h
  refine ⟨X.lat ⊓ sub R ⊔ twist H X.lat, by sites [x.lies], sup_le inf_le_left (twist_le _ p), ⟨H, le_sup_right⟩,
    (add_le_add (x.share_rel_le _ R (fun _ => le_rfl) p) (x.share_rel_le _ R (fun _ => le_rfl) p)).trans (by nlinarith), ?_⟩
  rw [Frame.len, div_le_iff₀ x.unit_pos, inf_sup_assoc_of_le _ (twist_le _ p), len_inf, sup_comm, len_target _ _ p, span_lat]
  dsimp only at big; nlinarith [x.unit_pos]

theorem balanced (p : 0 < H) (e : 0 < ε) :
    ∀ᶠ X in 𝓕.frames a b, ∀ J ≤ X.lat, X.lat ≲ J → a * b * H ≤ X.len X.lat J + a * b * X.share 𝓢.w (fun _ => H) J + ε := by
  filter_upwards [tendsto_pair.eventually (𝓕.le_hull pa pb p (div_pos e p)), eventually_valid] with X h x J i w
  have := x.hasLim; have κ := x.κ_pos
  rw [Frame.pair, x.mean_rank, Space.toSample₂, Samp.hullAt_sampled, Weight.hullAt, le_div_iff₀ p] at h
  replace h := h.trans (𝓢.w.lenHull_le _ _ i w)
  rw [x.len_eq, x.lenShare_eq] at h
  refine le_of_mul_le_mul_left ?_ x.unit_pos
  linear_combination h + X.κ * X.rank * div_mul_cancel₀ ε p.ne'

end Frames
end RankTwoForms.Heights.Complete
