import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.InteriorTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.RayBounds

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {F Ω ι : Type} [OpField F] [OpField Ω]
  {E : Y.Sheaf H} [HasLengths E.M] {L : Model.Over.Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Prime.Yoneda.Exchange Y.C F} {T : Prime.Yoneda.NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Prime.Yoneda.Plane S φ T.reserved} {U J N : GradedSubmodules E.M} {c h o v w x z z' : Deg H} {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {e η : ℝ} {k : ℕ}

variable (T U J N o h w c v x k η) in
structure Halves : Prop where
  le : U ≤ J ∧ U ≤ N
  fg (a : Deg H) : (U.1 a).FG ∧ (J.1 a).FG ∧ (N.1 a).FG
  parted : ∀ n ∈ Icc 1 k, Often T (n • h + c) o η (Prime.Split.row (J ⊔ N)) ∧ Often T (n • h + c) o η fun a => ex ((J ⊓ N).1 a) (U.1 a)
  steady : ∀ n ∈ Icc 1 k, Often T (n • h + c) o η fun a => Prime.Split.loss J a (a + v)
  interior (i j : ℕ) : i + j ∈ Icc 1 k → ∀ 𝔸 [Transport.Same (Y.all.axes H) 𝔸], 𝔸.h = h + w → Often T (i • h + j • (h + w) + (c + v)) o η (submoduleKoszulLength 𝔸.cen (h + w) (Prime.Split.whole J))
  rest : ∀ n ∈ Icc 1 k, ∀ 𝔸 [Transport.Same (Y.all.axes H) 𝔸], 𝔸.h = h → Often T (n • h + c) o η (submoduleKoszulLength 𝔸.cen h (Prime.Split.whole N))
  kill : ∃ (e g σ s y : _) (δ : ℝ) (Z Z' : GradedSubmodules E.M), (IsConvex e.1 ∧ IsConvex (h - 2 • e).1 ∧ σ ∈ Y.all.deg H e ∧ Y.all.of g s * Y.all.of x 1 = y * σ) ∧
    (0 < δ ∧ δ ≤ 1 ∧ IsConvex g.1 ∧ IsConvex (δ • h - g).1) ∧ (∀ a, (Z.1 a).FG ∧ (Z'.1 a).FG) ∧
    (∀ a, RamanujanBound.rank ((Prime.Split.sq ⊤ N).act a (a + e) σ) ≤ Prime.Split.row Z a ∧ ex ⊤ (reached N g s a) ≤ Prime.Split.row Z' a) ∧ ∀ n ∈ Icc 1 k,
      Often T (n • h + c) o η (Prime.Split.row Z) ∧ ∀ j : ℕ, j * δ ≤ 1 →
        Often T (n • h + j • g + c) o (η / δ) (Prime.Split.row N) ∧ Often T (n • h + (j + 1) • g + c) o η (Prime.Split.row Z')

variable (bed : IsDyadic L W o z z' 𝒰 m p e)
include bed

theorem IsDyadic.leg (i) : twists 0 z z' (m i, m i + p i, m i) ∈ (Y.all.rich H).nef := have k := bed.ray.pos i; bed.slant.isConvex ⟨k.1.le, (add_pos k.1 k.2).le, k.1.le⟩

theorem IsDyadic.exists_modulus (cv : IsConvex h.1) (n) : ∃ μ > 0, ∃ ν : ℝ → ℝ, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧
    ∀ᶠ i in 𝒰, ∀ μ' ≥ μ, ∀ ν' ≥ ν, HasModulus (long h 0 z z' m p i) (μ' * (p i * m i)) ν' E.M n := by
  obtain ⟨α, β, whole⟩ := bed.whole
  obtain ⟨μ, μ0, ν, lim, le, k⟩ := exists_grid_modulus (z := (β + 1) • z) (z' := (α + 1) • z') (.refl _) L (IsLeg.nsmul _ (bed.slant.legs z.1 (by simp)))
    (IsLeg.nsmul _ (bed.slant.legs z'.1 (by simp))) cv bed.fit.thick bed.fit.big n
  refine ⟨2 * μ, by positivity, ν, lim, le, bed.le.mono fun i l μ' x ν' y c lo hi => ?_⟩
  obtain ⟨⟨a, b, e₁, e₂⟩, m0, p0⟩ := And.intro (whole i) (bed.ray.pos i)
  specialize k a b
  rw [show h + (2 ^ a • (β + 1) • z + 2 ^ b • (α + 1) • z') = long h 0 z z' m p i by rw [long, e₁, e₂]; ext; simp [twists]; ring] at k
  have less : (2 : ℝ) ^ a * 2 ^ b ≤ (m i + p i) * m i := by rw [e₁, e₂]; gcongr ?_ * ?_ <;> exact le_mul_of_one_le_left (by positivity) (by simp)
  have more : μ * (2 ^ a * 2 ^ b) ≤ μ' * (p i * m i) := by grw [less]; nth_grw 1 [l, x]; linarith only
  exact (k.sheaf (Divisors.add_mem cv (bed.leg i)) c lo hi).imp (·.trans more) fun k δ p => (k δ p).le (mul_le_mul (y δ) more (by positivity) ((p.trans (le δ)).trans (y δ)))

set_option maxHeartbeats 1600000 in
theorem IsDyadic.eventually_splits (s : Halves T U J N c h o v w x η (k + slantCount d k)) (am : IsAmple (Y.all.rich H) h) (cw : IsConvex w.1) (cc : IsConvex c.1) (cv : IsConvex (c + v).1) (pos : 0 < η) :
    ∀ᶠ i in 𝒰, Splits U J N (long h 0 z z' m p i) w (c + o) v x k ((8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)) * (η * (p i * m i))) := by
  obtain ⟨le, fg, parted, steady, interior, rest, e, g, σ, s, y, δ, Z, Z', ⟨ce, half, rel⟩, ⟨δ0, δ1, cg, narrow⟩, fin, bound, small⟩ := s
  have := E.plain.space; have := longTwistFlawConstantCost_pos (d := d) k
  have fill {V : GradedSubmodules E.M} (fg : ∀ a, (V.1 a).FG) := fills_lift (L := L) (J := .refl _) bed.fit.big bed.taut fg
  simp only [forall_and] at fg fin
  have row (n : ℕ) : IsConvex (n • h + c).1 := Divisors.add_mem (multiple am.nef n) cc
  have more {n} (m : n ∈ Icc 1 k) := Icc_subset_Icc_right (k.le_add_right (slantCount d k)) m
  have ray {f b η n} (r : HasRates T o f) (o' : n ∈ Icc 1 k) (c : IsConvex (b : Deg H).1) (l : Often T b o η f) (pos : 0 < η) :
      ∀ᶠ i in 𝒰, ∀ a, b + o + n • long 0 0 z z' m p i = a → f a ≤ 4 * k ^ 2 * (η * (p i * m i)) := (bed.eventually_le r c l pos (mem_Icc.1 o').1).mono fun i l a e =>
    e ▸ l.trans (by obtain ⟨_, _⟩ := bed.ray.pos i; have := (mem_Icc.1 o').2; gcongr)
  have steps : {j : ℕ | j * δ ≤ 1}.Finite := (Set.finite_Iic ⌊1 / δ⌋₊).subset fun j l => Nat.le_floor ((le_div_iff₀ δ0).2 l)
  have far (n j : ℕ) : IsConvex (n • h + j • g + c).1 := Divisors.add_mem (Divisors.add_mem (multiple am.nef n) (multiple cg j)) cc
  have rJ := bed.rates_row fg.2.1
  have r₁ : HasRates T o fun a => ex ((J ⊓ N).1 a) (U.1 a) := by
    convert (bed.rates_row fg.1).add_mul (bed.rates_row (U := J ⊓ N) fun a => ((fill fg.2.1 a).inf (fill fg.2.2 a)).1) (-1) using 2 with a
    rw [ex_of_le (le_inf le.1 le.2 a), Prime.Split.row, Prime.Split.row, ex_of_le le_top, ex_of_le le_top]; ring
  have r₂ : HasRates T o fun a => Prime.Split.loss J (a + c) (a + c + v) := by
    convert ((rJ.shift cc).add_mul (rJ.shift cv) 1).add_mul (HasRates.shift (c := cc) <| bed.rates_row (U := Prime.Split.inner J v) fun a =>
      (((Prime.Ends.plainLim L bed.fit.big bed.taut).exists_sends _).choose_spec.comap (fill fg.2.1 _)).1) (-2) using 2 with a
    rw [Prime.Split.row_inner, Prime.Split.loss, add_assoc a]; ring
  have loses {n} (l : n ∈ Icc 1 k) : ∀ᶠ i in 𝒰, ∀ a, n • h + c + o + n • long 0 0 z z' m p i = a → Prime.Split.loss J a (a + v) ≤ 4 * k ^ 2 * (η * (p i * m i)) :=
    (ray (b := n • h) r₂ l (multiple am.nef n) (Frequently.mono (steady n (more l)) fun _ k => by simpa only [add_right_comm _ c o, add_right_comm _ c (T.deg _)] using k) pos).mono
      fun _ k a e => by simpa only [sub_add_cancel] using k (a - c) (by rw [← e]; abel)
  filter_upwards [(Icc 1 k).eventually_all.2 fun n i => (ray (bed.rates_row (U := J ⊔ N) fun a => (fg.2.1 a).sup (fg.2.2 a)) i (row n) (parted n (more i)).1 pos).and <|
    (ray r₁ i (row n) (parted n (more i)).2 pos).and <| (loses i).and <| (ray (bed.rates_row fin.1) i (row n) (small n (more i)).1 pos).and <|
      steps.eventually_all.2 fun j l => (ray (bed.rates_row fg.2.2) i (far n j) ((small n (more i)).2 j l).1 (div_pos pos δ0)).and
        (ray (bed.rates_row fin.2) i (far n _) ((small n (more i)).2 j l).2 pos),
    (Icc 1 k).eventually_all.2 fun n i => bed.eventually_smooth fg.2.2 k (row n) am pos fun j l => by
      rw [add_right_comm, ← add_smul]; exact rest _ (by rw [mem_Icc] at i ⊢; omega),
    (Iic k).eventually_all.2 fun a _ => (Iic k).eventually_all.2 fun b _ => eventually_imp_distrib_left.2 fun i : a + b ∈ Icc 1 k =>
      bed.eventually_smooth (b := a • h + b • (h + w) + (c + v)) fg.2.1 k (Divisors.add_mem (Divisors.add_mem (multiple am.nef a) (nsmul_mem (am.add cw).nef b)) cv)
        (am.add cw) pos fun j l => by rw [add_right_comm _ (c + v), add_assoc (a • h), ← add_smul]; exact interior _ _ (by rw [mem_Icc] at i ⊢; omega)] with i rows second first
  obtain ⟨m0, p0⟩ := bed.ray.pos i
  have l₁ : 4 * k ^ 2 * (η * (p i * m i)) ≤ (8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)) * (η * (p i * m i)) := by rw [← sub_nonneg]; ring_nf; positivity
  have l₂ : (2 * longTwistFlawConstantCost d k + 1) * (η * (p i * m i)) ≤ (8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)) * (η * (p i * m i)) := by rw [← sub_nonneg]; ring_nf; positivity
  have eq (n : ℕ) : n • h + c + o + n • long 0 0 z z' m p i = n • long h 0 z z' m p i + (c + o) := by ext; simp; ring
  obtain ⟨⟨𝔸, y₁, -, same, d₁, x₁⟩, 𝔹, y₂, -, same', d₂, x₂⟩ := And.intro (exists_charted ((am.add (bed.leg i)).add cw)) (exists_charted (am.add (bed.leg i)))
  refine ⟨le, fun n m => ⟨((rows n m).1 _ (eq n)).trans l₁, ((rows n m).2.1 _ (eq n)).trans l₁⟩, fun n m => by rw [← add_assoc _ _ v]; exact ((rows n m).2.2.1 _ (eq n)).trans l₁,
    ⟨𝔸, same, d₁, ?_⟩, ⟨𝔹, same', d₂, ?_⟩, e, g, σ, s, y, δ, 4 * k ^ 2 * (η / δ * (p i * m i)), 4 * k ^ 2 * (η * (p i * m i)),
    ⟨ce, Lat.conv (Divisors.add_mem half (bed.leg i)) (add_sub_right_comm ..), rel⟩,
    fun n m => by rw [add_right_comm _ e]; exact (bound _).1.trans (((rows n m).2.2.2.1 _ (eq n)).trans l₁),
    ⟨δ0.le, δ1, .of_nef cg (Lat.conv (Divisors.add_mem narrow (Divisors.smul_mem δ0.le (bed.leg i))) (by ext; simp; ring))⟩,
    fun n m j l => ((rows n m).2.2.2.2 j l).imp (· _ (by ext; simp; ring)) fun k => (bound _).2.trans (k _ (by ext; simp; ring)),
    le_of_eq_of_le (b := 8 * k ^ 2 * (η * (p i * m i))) (by field_simp; ring) (by rw [← sub_nonneg]; ring_nf; positivity)⟩
  · rintro _ ⟨a, b, m, rfl⟩; have l := mem_Icc.1 m
    exact le_of_eq_of_le (congrArg _ (by ext; simp; ring))
      ((first a (mem_Iic.2 (by omega)) b (mem_Iic.2 (by omega)) m 𝔸 y₁ (by rw [d₁]; ext; simp; ring) (d₁ ▸ x₁) 0 k.zero_le _ l.2 l.1).trans l₂)
  rintro _ ⟨n, m, rfl⟩; have l := mem_Icc.1 m
  exact le_of_eq_of_le (congrArg _ (by ext; simp; ring)) ((second n m 𝔹 y₂ (by simp [d₂]) (d₂ ▸ x₂) 0 k.zero_le _ l.2 l.1).trans l₂)

omit bed

variable (L U J h w z z' 𝒰 m p η) in
def AreClose (ray : IsRay 𝒰 m p) (𝒯 : Deg H → Set (Transport.Test H)) (a b : Deg H) (δ : ℝ) : Prop := ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ K K',
  ∃ (Q : Strong.Rounded Y (long h 0 z z' m p i) η ω) (Q' : Strong.Rounded Y (long (h + w) 0 z z' m p i) η ω), Mirrors Q (ray.weight i) (part ⊤) (part (lift L K U)) a ∧
    Mirrors Q' (ray.weight i) (part ⊤) (part (lift L K' J)) b ∧ ∀ τ ∈ 𝒯 (long h 0 z z' m p i), |τ Q.chi - τ Q'.chi| ≤ δ + ε

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_close : ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ {H : (convex P).Convex} {𝒯 D} {b x u : Deg H} {a r : ℝ}, Strong.HasNorm X 𝒯 D ∅ b a → Strong.HasNorm X 𝒯 0 {x.1} b 0 → Strong.Grows 𝒯 → 0 ≤ a →
    IsConvex b.1 → 0 ≤ b.1 → IsConvex x.1 → 0 ≤ x.1 → 0 ≤ u.1 → X.Negligible b u → 0 < r →
    ∀ {F Ω ι : Type} [OpField F] [OpField Ω] {Y : X.Over} {E : Y.Sheaf H} [HasLengths E.M] {L : Model.Over.Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Prime.Yoneda.Exchange Y.C F}
      {T : Prime.Yoneda.NearSectionPair H S} {φ : F →ₒ Ω} {W : Prime.Yoneda.Plane S φ T.reserved} {𝒰 : Ultrafilter ι} {o z z' m p e} (bed : IsDyadic L W o z z' 𝒰 m p e) {U J N : GradedSubmodules E.M} {c h v w η},
      Halves T U J N c h o v w x η k → IsAmple (Y.all.rich H) h → IsConvex w.1 → IsConvex c.1 → IsConvex (c + v).1 → 0 ≤ v.1 → 0 < η →
      (∀ n : ℝ, ∀ᶠ i in 𝒰, letI l := long h 0 z z' m p i; IsConvex (l.1 - D) ∧ IsConvex (l - r • (Tests.Space.polar H + n • b)).1 ∧ ∀ j ≤ k, IsConvex (l - j • (x - u)).1) →
      AreClose L U J h w z z' 𝒰 m p (C * η) bed.ray 𝒯 (c + o) (c + o + v) (a * C * η) := by
  obtain ⟨k, C, C0, parts⟩ := exists_parts X
  have := longTwistFlawConstantCost_pos (d := d) k
  refine ⟨k + slantCount d k, C * (8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)), by positivity, ?_⟩
  intro H 𝒯 D b x u a r norm zero grows a0 cb b0 cx x0 u0 small r0 F Ω ι _ _ Y E _ L _ _ S T φ W 𝒰 o z z' m p e bed U J N c h v w η halves am cw cc cv v0 pos deep
  have top (g : Deg H) : ∀ᶠ n : ℕ in atTop, ∀ i, IsConvex (n • long h 0 z z' m p i - g).1 := let ⟨y, dom⟩ := Finer.exists_dom am g
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop y).mono fun n l i => Lat.conv (Divisors.add_mem (dom.of_le am.nef l).2 (nsmul_mem (bed.leg i) n)) (by ext; simp; ring)
  obtain ⟨n, t₁, t₂⟩ := ((top (c + o)).and (top (c + o + v))).exists
  obtain ⟨⟨μ, μ0, ν, lim, le, thin⟩, μ', -, ν', lim', -, thin'⟩ := And.intro (bed.exists_modulus am.nef (k + n)) (bed.exists_modulus (h := h + w) (am.add cw).nef (k + n))
  replace lim : Tendsto (ν ⊔ ν') (𝓝[>] 0) (𝓝 0) := by simpa using lim.sup_nhds' lim'
  refine ⟨((ν ⊔ ν') · * (C * (μ ⊔ μ'))), by simpa using lim.mul_const _, fun ε ε0 => ?_⟩
  obtain ⟨t, parts⟩ := (parts (μ := μ ⊔ μ') norm zero grows bed.fit.big a0 cb b0 cx x0 u0 small r0 lim (le_sup_of_le_left <| le ·) (by positivity) ε0).exists
  filter_upwards [deep t, thin, thin', bed.eventually_splits halves am cw cc cv pos] with i ⟨above, deep, poles⟩ thin thin' splits K K'
  obtain ⟨m0, p0⟩ := bed.ray.pos i
  have eq : long (h + w) 0 z z' m p i = long h 0 z z' m p i + w := add_right_comm ..
  have start : IsConvex (c + o).1 := Divisors.add_mem cc bed.start; have weight : (bed.ray.weight i : ℝ) = (p i * m i)⁻¹ := rfl
  have w0 : 0 < bed.ray.weight i := NNReal.coe_pos.1 (weight ▸ by positivity)
  obtain ⟨G, Q, ⟨n₁, u₁⟩, ⟨n₂, u₂⟩, close⟩ := parts (n := n) deep above (fun j l => poles j (by omega)) (am.add (bed.leg i)) cw v0
    (List.forall_mem_cons.2 ⟨⟨start, t₁ i⟩, List.forall_mem_singleton.2 ⟨add_right_comm c v o ▸ Divisors.add_mem cv bed.start, t₂ i⟩⟩) (mul_pos p0 m0).le
    (List.forall_mem_cons.2 ⟨thin _ le_sup_left _ le_sup_left, List.forall_mem_singleton.2 (eq ▸ thin' _ le_sup_right _ le_sup_right)⟩) splits
  rw [← eq] at n₂ u₂
  rw [show C * ((8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)) * (η * (p i * m i))) = C * (8 * k ^ 2 + (2 * longTwistFlawConstantCost d k + 1)) * η / bed.ray.weight i from by rw [weight]; field_simp] at n₁ n₂
  rw [show ((ν ⊔ ν') · * (C * ((μ ⊔ μ') * (p i * m i)))) = ((ν ⊔ ν') · * (C * (μ ⊔ μ')) / bed.ray.weight i) from funext fun _ => by rw [weight]; field_simp] at u₁ u₂
  obtain ⟨⟨A, e₁, m₁⟩, B, e₂, m₂⟩ := And.intro (exists_rounded (L := L) (J := K) bed.fit.big bed.taut (halves.fg · |>.1) w0 n₁ u₁)
    (exists_rounded (L := L) (J := K') bed.fit.big bed.taut (halves.fg · |>.2.1) w0 n₂ u₂)
  refine ⟨A, B, m₁, m₂, fun τ o => ?_⟩
  grw [e₁, e₂, map_smul, map_smul, ← smul_sub, smul_eq_mul, abs_mul, close τ o, NNReal.abs_eq, weight]; exact le_of_eq (by field_simp)

theorem AreClose.value_eq_interior_approx {ray : IsRay 𝒰 m p} {𝒯 τ q K K' f g δ δ₁ δ₂} (k : AreClose L U J h w z z' 𝒰 m p η ray 𝒯 (q • h + o) (q • (h + w) + c) δ) (mem : ∀ᶠ i in 𝒰, τ i ∈ 𝒯 (long h 0 z z' m p i))
    (x : IsTestValue (T := T) (J := K) h o 0 z z' q τ ray ⊤ (lift L _ U) f η δ₁) (y : IsTestValue (T := T) (J := K') (h + w) c 0 z z' q τ ray ⊤ (lift L _ J) g η δ₂) (s) :
    |f s - g s| ≤ δ₁ + δ₂ + δ := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨ω, lim, k⟩ := k
  obtain ⟨i, k, mem, x, y⟩ := ((k ε pos).and (mem.and ((x lim).and (y lim)))).exists
  obtain ⟨Q, Q', a, b, l⟩ := k (K.trans T.free) (K'.trans T.free)
  replace x := abs_le.1 (x Q a s); replace y := abs_le.1 (y Q' b s); replace l := abs_le.1 (l _ mem)
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at x y <;> exact abs_le.2 ⟨by linarith, by linarith⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
