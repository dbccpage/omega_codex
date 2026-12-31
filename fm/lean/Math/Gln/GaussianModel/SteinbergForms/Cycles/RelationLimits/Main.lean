import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ExactToApproximate
import Gln.GaussianModel.SteinbergForms.Cycles.EdgeWidthAdditivity

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : DimGroup} {P P' I ι κ : Type} [MulAction G P] [MulAction G P']
  [Fintype ι] [Fintype κ] {S : Variety Ω G P} [S.Smooth] {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G} {e : G → ℝ} {c : (κ ⊕ κ ≃ ι) → ℝ}
  {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] [∀ i, IsRich (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I}
  {V : ∀ i, Variety (E i) G (Z i)} {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} [∀ i, (V i).Smooth] [V'.Smooth] {K : ∀ i, (V i).Ground} {K' : V'.Ground}

namespace Cycle

theorem Term.Valid.tendsto_matched (n : Integrable e) (s : ℝ) (one : 1 ≤ s) : ∃ w₀, ∀ w ≥ w₀, ∀ {Y : Term Ω G P ι Unit} {U M} {N N' : Tuple Ω G P κ} {β : ℕ → Cell G},
    Y.Valid F U → U.Countable → (∀ i, S.Fits (M.frame i) (Y.cell i)) → Tuple.IsFresh M F U (fun _ _ => s) → N.IsFresh F (U ∪ M.sites) (fun _ _ => w) →
    N'.IsFresh F U (fun _ _ => w + (s + s)) → Tendsto β atTop G.thin → (∀ᶠ x in atTop, Stop.IsSlim ⟨M, fun _ => β x⟩ F s) →
      Tendsto (fun x => (M.unit * ∏ _ : ι, (β x).area)⁻¹ * matched e c ((Y.hang ⟨M, fun _ => β x⟩).number N)) atTop (𝓝 (matched e c (Y.number N'))) := by
  obtain ⟨w₀, h⟩ := Sheaf.exists_quotRank_relations_le G ι κ s
  refine ⟨max 1 w₀, fun w l Y U M N N' β y u f m a b t slim => ?_⟩
  obtain ⟨C, h⟩ := h w
  simp only [← matched_mul]; simp only [matched, inv_mul_eq_div]
  refine tendsto_finsetSum _ fun σ _ => .const_mul _ (tendsto_integral_filter_of_dominated_convergence _ (slim.mono fun x k => ?_)
    (slim.mono fun x k => .of_forall fun g => ?_) ((integrable_prod (κ := κ) n).norm.mul_const |C|)
    (.of_forall fun g => (y.tendsto_hang u f m.off a σ (by simp only [m.width]; exact b) _ (β := fun x _ => β x) fun _ => t).const_mul _))
  · exact (integrable_prod n).1.mul (((continuous_number (Y := Y.hang _) (a.joins (fun _ _ => le_of_max_le_left l) k Set.subset_union_right _)).comp
      (continuous_shifts σ)).div_const _).aestronglyMeasurable
  have := M.unit_pos; have := N.unit_pos; have := (β x).area_nonneg
  rw [norm_mul]; gcongr
  rw [Real.norm_of_nonneg (div_nonneg (by exact div_nonneg (exc_nonneg ..) N.unit_pos.le) (by positivity))]
  refine div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ((number_le_quotRank_relations_div ..).trans ((div_le_iff₀ N.unit_pos).2
    ((h k (a.off.mono_left Set.subset_union_right) (fun k => ⟨a.mem k, by simp [a.width, le_of_max_le_right l]⟩) _ _).trans ?_)))
  grw [← le_abs_self C]; exact le_of_eq (by ring)

def HasWidths (F : S.Ground) : List (Stop Ω G P ι) → List ℝ → Prop := List.Forall₂ fun T s => T.IsSlim F s ∧ ∀ i a, (T.frame i).width a = s

variable {F₁ : S.Ground} (more : F.GroundFieldLe F₁)

omit [IsRich Ω] [S.Smooth] in
include more in
theorem IsPath.of_le {l : List (Stop Ω G P ι)} {v U} (h : IsPath F v U l) : IsPath F₁ v U l := by
  induction l generalizing U with
  | nil => trivial
  | cons T l i => exact ⟨{ h.1 with mem a := more.frames (h.1.mem a) }, h.2.1, i h.2.2⟩

include more in
variable (F e c) in
theorem exists_unhang (n : Integrable e) (v : ℝ) (ws : List ℝ) (b : ∀ s ∈ ws, s ∈ Set.Icc 1 v) : ∃ x₀, ∀ x ≥ x₀, ∀ N (a : Fin N → ℝ) (Y : Term Ω G P ι Unit) U,
    Y.Valid F₁ U → U.Countable → (∀ s ∈ ws.head?, ∀ i a, S.bound * (Y.cell i).peak a ≤ s) →
    (∀ l, HasWidths F l ws → Turns S l → IsPath F v U l → ∀ M : Fin N → Tuple Ω G P κ, (∀ j, (M j).IsFresh F (U ∪ sitesOf l) fun _ _ => x + j.1) →
      ∑ j, a j * matched e c ((Y.along l).number (M j)) = 0) →
    ∀ M : Fin N → Tuple Ω G P κ, (∀ j, (M j).IsFresh F U fun _ _ => 2 * ws.sum + (x + j.1)) → ∑ j, a j * matched e c (Y.number (M j)) = 0 := by
  induction ws with
  | nil => exact ⟨0, fun x _ N a Y U _ _ _ h M m => h [] .nil nofun trivial M (by simpa using m)⟩
  | cons s ws i =>
  obtain ⟨b, k⟩ := List.forall_mem_cons.1 b
  obtain ⟨x₀, i⟩ := i k; obtain ⟨w₀, t⟩ := Term.Valid.tendsto_matched (F := F₁) (c := c) n s b.1
  have up {κ} {M : Tuple Ω G P κ} {U w} (h : M.IsFresh F U w) : M.IsFresh F₁ U w := { h with mem a := more.frames (h.mem a) }
  refine ⟨max 1 (max x₀ w₀), fun x l N a Y U y u f h N' n' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at l
  have le (j : Fin N) : x ≤ 2 * ws.sum + (x + j.1) := by linarith [List.sum_nonneg fun s m => zero_le_one.trans (k s m).1, j.1.cast_nonneg (α := ℝ)]
  obtain ⟨M, m⟩ := F.exists_isFresh u (w := fun (_ : ι) _ => s) fun _ _ => one_pos.trans_le b.1
  choose R r using fun j : Fin N => F.exists_isFresh (u.union M.countable) (w := fun (_ : κ) _ => 2 * ws.sum + (x + j.1)) fun _ _ => by linarith [le j, l.1]
  obtain ⟨β, thin⟩ := G.thin.exists_seq_tendsto
  have fit (i) : S.Fits (M.frame i) (Y.cell i) := ⟨F.subset (m.mem i), (y.fits i).small, m.width i ▸ f s rfl i⟩
  have := S.bound_pos
  have slim : ∀ᶠ x in atTop, Stop.IsSlim ⟨M, fun _ => β x⟩ F s := by
    filter_upwards [thin.eventually (Cell.thin_peak_le (w := fun _ => 1 / (2 * S.bound)) fun _ => by positivity),
      eventually_all.2 fun i => thin.eventually (S.thin_fits (fit i).mem)] with x p q
    exact ⟨m.mem, by simp [m.width, b.1], fun i => (q i).small, fun _ a => (le_div_iff₀' (by positivity)).1 (p a)⟩
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun j _ => (t _ (l.2.2.trans (le j)) y u fit (up m) (up (r j))
    (by convert up (n' j) using 3; rw [List.sum_cons]; ring) thin (slim.mono fun _ h => { h with mem := (up m).mem })).const_mul (a j))
    tendsto_const_nhds
    ((slim.and ((Cell.tendsto_star_thin.comp thin).eventually (Cell.thin_support S.nhd_mem))).mono fun z ⟨q, star⟩ => ?_)
  simp only [mul_left_comm (a _), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (i x l.2.1 N a _ _ (y.hang' (T := ⟨M, fun _ => β z⟩) (up m).mem (q.fits q) fit m.off) (u.union M.countable)
    (fun t m i a => by have : 2 * S.bound * (β z).peak a ≤ 1 := q.peak i a; change _ * (β z).peak a ≤ _; linarith [(k t (List.mem_of_mem_head? m)).1])
    (fun l w t p T o => h (_ :: l) (.cons ⟨q, by simp [m.width]⟩ w) (List.forall_mem_cons.2 ⟨fun _ => star, t⟩)
      ⟨q.mono b.2, m.off, p⟩ T (by simpa only [sitesOf_cons, Set.union_assoc] using o)) R r)

omit [IsRich Ω] [S.Smooth] in
theorem HasWidths.isPath {l : List (Stop Ω G P ι)} {k v v' U} (h : HasWidths F l (.replicate k v)) (p : IsPath F v' U l) : IsPath F v U l := by
  induction k generalizing l U with
  | zero => cases h; trivial
  | succ k i => obtain _ | ⟨a, h⟩ := h; exact ⟨a.1, p.2.1, i h p.2.2⟩

include more in
theorem obeys_of_nearly (same : F₁.const ≤ F.const) (n : Integrable e) {k L} (h : ∀ v, ∃ w, ∀ v' ≥ v, ∀ t, ∃ q : InequalityConstants ι, q.k = k ∧ q.L = L ∧ q.v = v ∧ q.w = w ∧ q.v' = v' ∧ t ≤ q.w' ∧
    q.Sound G κ ∧ Nearly F e c q) : F₁.Obeys e c := Variety.Ground.obeys_iff.2 fun Y v₀ b => by
  obtain ⟨w₁, flat⟩ := b.exists_flat (κ := ι) (2 * k + 1); obtain ⟨w₂, flat'⟩ := b.exists_flat (κ := κ) (2 * k + 1 + (L + 2))
  obtain ⟨w₃, l₃, -, poly⟩ := b.exists_hasPoly κ; obtain ⟨U, u, o⟩ := Y.exists_liesOn
  obtain ⟨v, one, v₁, v₂, v₃⟩ : ∃ v, 1 ≤ v ∧ w₁ ≤ v ∧ w₂ ≤ v ∧ w₃ ≤ v := ⟨max (max 1 w₁) (max w₂ w₃), by simp⟩
  obtain ⟨w, h⟩ := h v
  choose C nice using b.isNice (κ := κ)
  suffices ∀ᶠ t in atTop, matched e c (fun (π : ι → κ) g => (Y.poly S π g).eval fun _ => t) = 0 by
    obtain ⟨t, z⟩ := eventually_atTop.1 this; obtain ⟨N, a, k⟩ := exists_weights (κ × Fin 2) G.m t
    unfold Sheaf.euler; simp only [← k _ (b.degreeOf_le _ _) 0]
    rw [matched_sum n a fun _ => nice _]; exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (z (0 + (t + j.1)) (by simp))
  refine eventually_atTop.2 ⟨2 * (v + ((2 * k + 1) * v + (max v w + (L + 1) * v))), fun t l => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, 2 * (v + ((2 * k + 1) * v + (s + (L + 1) * v))) = t := ⟨t / 2 - (2 * k + L + 3) * v, by ring⟩
  obtain ⟨lv, lw⟩ : v ≤ s ∧ w ≤ s := max_le_iff.1 (by linarith)
  obtain ⟨x₀, unhang⟩ := exists_unhang F e c more n s (v :: (.replicate (2 * k + 1) v ++ s :: .replicate (L + 1) v)) (by simp [one, lv, one.trans lv])
  obtain ⟨q, rfl, rfl, rfl, rfl, rfl, big, ⟨pos, wide, sound⟩, near⟩ := h s lv (max v x₀)
  clear h l
  have le (j : Fin q.N) : q.v ≤ q.w' + j.1 := le_add_of_le_of_nonneg (le_of_max_le_left big) (by positivity)
  have sum : (q.v :: (.replicate (2 * q.k + 1) q.v ++ q.v' :: .replicate (q.L + 1) q.v)).sum = q.v + ((2 * q.k + 1) * q.v + (q.v' + (q.L + 1) * q.v)) := by simp
  have nonneg : 0 ≤ 2 * (q.v + ((2 * q.k + 1) * q.v + (q.v' + (q.L + 1) * q.v))) := by have := one.trans lv; positivity
  rw [sum] at unhang; generalize 2 * (q.v + ((2 * q.k + 1) * q.v + (q.v' + (q.L + 1) * q.v))) = t at *
  choose M m using fun j : Fin q.N => F.exists_isFresh u (w := fun (_ : κ) _ => t + (q.w' + j.1)) fun _ _ => by linarith [le j]
  refine (mul_eq_zero_iff_left Y.unit_pos.ne').1 <| .trans ?_ (unhang q.w' (le_of_max_le_right big) _ q.weight Y.term U (b.isOver.valid o) u
    (by rintro _ ⟨⟩ i a; exact ((b.fits i).wide a).trans ((b.within.width i a).2.trans (l₃.trans v₃))) (fun l ws turns path M m => ?_) M m)
  · simp only [← sound _ (b.degreeOf_le _ _) fun _ => t]
    rw [matched_sum n _ fun _ => nice _, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← matched_mul]; congr 2; ext π g
    rw [Sheaf.term_number, poly π g (M j) (fun _ => F.subset ((m j).mem _)) (fun _ _ => by rw [(m j).width]; linarith [le j]) (o.mono (m j).off.subset_compl_right)]
    simp only [(m j).width]
  obtain _ | @⟨T, _, l, _, ⟨slim, wT⟩, ws⟩ := ws
  obtain ⟨p, l, rfl, hp, hl⟩ : ∃ p l', p ++ l' = l ∧ HasWidths F p _ ∧ HasWidths F l' _ :=
    ⟨_, _, List.take_append_drop .., List.forall₂_take_append _ _ _ ws, List.forall₂_drop_append _ _ _ ws⟩
  have mem := (path.of_le more).1.mem
  have y := (b.isOver.valid o).hang' mem (slim.fits slim) (fun i => b.fits_of (mem i) (fun a => wT i a ▸ l₃.trans v₃) i) path.2.1
  replace y : (Y.term.hang T).Valid F (U ∪ T.sites) := { y with mem := slim.mem, const := ⟨same y.const.1, same y.const.2⟩ }
  have lp : p.length = 2 * q.k + 1 := by simpa using hp.length_eq
  have ll : l.length = q.L + 2 := by simpa using hl.length_eq
  obtain ⟨pp, pl⟩ := isPath_append.1 path.2.2
  rw [sitesOf_cons, ← Set.union_assoc] at m
  choose N f using fun x : q.W => F.exists_isFresh ((u.union T.countable).union (countable_sitesOf p)) (w := x.1) fun i a => one_pos.trans_le (q.wide x x.2 i a)
  have zero (x) (k : x ≤ q.k) : Config.value (q := q) ⟨Y.term.hang T, p, l, N, M⟩ e c x = 0 := by
    refine abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const_mul (Config.cost (q := q) ⟨Y.term.hang T, p, l, N, M⟩ e c)).tendsto' 0 0 (mul_zero _)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) (mem_of_superset (Ioo_mem_nhdsGT (one_div_pos.2 pos)) fun η i => ?_))
    refine near ⟨Y.term.hang T, p, l, N, M⟩ _ η ⟨u.union T.countable, y, slim, hp.isPath pp, pl, ⟨lp, ll⟩, by obtain _ | ⟨a, _⟩ := hl; simp [a.2, lw],
      by obtain _ | ⟨_, h⟩ := hl; exact fun T m i a => (((HasWidths.isPath h pl.2.2).pairwise.1 T m).1.width i a).2,
      fun T m => turns T (.tail _ (List.mem_append_right _ m)), f, m⟩ i.1
      ((le_div_iff₀' pos).1 i.2.le) (fun x a r => i.1.trans_eq' ?_) x k
    exact y.gap_koszul slim (hp.isPath pp) (f x).off (flat _ _ _ o (IsPath.of_le more (l := T :: p) ⟨path.1, path.2.1, pp⟩) lp.le (by simp [wT, v₁]) (Set.union_assoc .. ▸ (f x).off)
      fun i => ⟨more.frames ((f x).mem i), fun a => (f x).width i ▸ v₁.trans (wide x x.2 i a)⟩) (by omega) |>.symm
  have key : ∀ j, ((Y.term.along (T :: (p ++ l))).number (M j)) = fun π g => ∑ x ∈ .range (q.k + 1), (-1) ^ x * ((Y.term.hang T).part (p ++ l) q.k x).number (M j) π g := by
    intro j; ext π g
    rw [Term.along_cons, y.number_along path.1 path.2.2 (m j).off (flat' _ _ _ o (path.of_le more) (by simp [lp, ll]) (by simp [wT, v₂]) (Set.union_assoc .. ▸ (m j).off)
      fun i => ⟨more.frames ((m j).mem i), fun a => (m j).width i ▸ v₂.trans (le j)⟩) (a := q.k) (by simp; omega), Finset.sum_range_succ]
    congr 1; exacts [Finset.sum_congr rfl fun x i => by rw [Term.part, ite_eq_left (Finset.mem_range.1 i)], by simp [Term.part]]
  have z := y.along path.1 path.2.2
  have nice (j x) := Term.isNice (S := S) (Y := (Y.term.hang T).part (p ++ l) q.k x) (M := M j) (by
    rw [Term.part_toStop]; exact (m j).joins (fun _ _ => one.trans (le j)) z.2 z.1.sites)
  simp only [key, matched_sum n _ (nice _), Finset.mul_sum, mul_left_comm (q.weight _)]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun x i => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (zero x (Finset.mem_range_succ_iff.1 i))

end Cycle
namespace Variety.Ground

theorem IsLim.alwaysObeys_of_powers (k : IsLim K K') (n : Integrable e) (h : ∀ᶠ i in 𝒰, ∀ 𝒱 (X : (K i).Power 𝒱), X.ground.Obeys e c) : K'.AlwaysObeys e c :=
  fun _ _ _ l j => have := l.smooth; have ⟨_, _, p⟩ := exists_inequalityConstants G ι κ V'.bound
  obeys_of_nearly (.refl _) le_rfl n fun v => (p v).imp fun _ p v' l t => have ⟨q, a, b, c, d, f, g, s, r⟩ := p v' l t
    ⟨q, a, b, c, d, f, g, s, .limit j n (.of_forall fun _ => .limit k n (h.mono fun i => r (k.bound_eq i) n))⟩

theorem alwaysObeys_of_powers (n : Integrable e) (h : ∀ 𝒱 (X : F.Power 𝒱), X.ground.Obeys e c) : F.AlwaysObeys e c :=
  fun _ _ _ l j => have := l.smooth; have ⟨_, _, p⟩ := exists_inequalityConstants G ι κ S.bound
  obeys_of_nearly (.refl _) le_rfl n fun v => (p v).imp fun _ p v' l t => have ⟨q, a, b, c, d, f, g, s, r⟩ := p v' l t
    ⟨q, a, b, c, d, f, g, s, .limit j n (.of_forall fun _ => r rfl n h)⟩

theorem AlwaysObeys.of_le {F₁ : S.Ground} (h : F.AlwaysObeys e c) (l : F.GroundFieldLe F₁) (k : F₁.const ≤ F.const) (n : Integrable e) : F₁.AlwaysObeys e c :=
  alwaysObeys_of_powers n fun 𝒱 X => have ⟨_, _, p⟩ := exists_inequalityConstants G ι κ S.bound; have same := congrArg (fun C : SubField Ω => C.upow 𝒱) (l.const.antisymm k)
    let Y : F.Power 𝒱 := { X with }
    obeys_of_nearly (F := Y.ground) ⟨same.le, Set.image_mono l.frames⟩ same.ge n fun v => (p v).imp fun _ p v' l t => have ⟨q, a, b, c, d, f, g, s, r⟩ := p v' l t
      ⟨q, a, b, c, d, f, g, s, .limit Y.isLim n (.of_forall fun _ => r rfl n fun _ X => h _ _ _ X.like X.isLim)⟩

theorem IsLim.alwaysObeys (k : IsLim K K') (n : Integrable e) (h : ∀ᶠ i in 𝒰, (K i).AlwaysObeys e c) : K'.AlwaysObeys e c :=
  k.alwaysObeys_of_powers n (h.mono fun _ h _ X => h _ _ _ X.like X.isLim)

theorem AlwaysObeys.obeys (h : F.AlwaysObeys e c) : F.Obeys e c :=
  have ⟨X⟩ : Nonempty (F.Power (pure 0)) := inferInstance; X.hom.obeys rfl X.ext.bound_eq X.ext.nhd_eq (h _ _ _ X.like X.isLim)

theorem Hom.alwaysObeys [S'.Smooth] (f : F.Hom F' τ) (a : τ.aut = .refl _) (b : S'.bound = S.bound) (s : S'.nhd = S.nhd) (n : Integrable e)
    (h : F'.AlwaysObeys e c) : F.AlwaysObeys e c := alwaysObeys_of_powers n fun 𝒱 X =>
  have ⟨Y⟩ : Nonempty (F'.Power 𝒱) := inferInstance
  (X.nonempty_hom Y f).some.obeys a (by rw [X.ext.bound_eq, Y.ext.bound_eq, b]) (by rw [X.ext.nhd_eq, Y.ext.nhd_eq, s]) (h _ _ _ Y.like Y.isLim)

end Variety.Ground
end SteinbergForms
