import Gln.GaussianModel.MaassForms.Curve.Frames

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Filter Topology Function Pointwise MulAction

variable {k : Lin} [Tensor k] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {I : Type}

theorem tendsto_far_of_injective (i : P →[G] P') (h : Injective i) : Tendsto i (far G P) (far G P') := by
  rintro s ⟨K, F, c, f, l⟩
  refine ⟨K, i ⁻¹' F, c, f.preimage h.injOn, fun x n => ?_⟩
  obtain ⟨g, m, y, a, e : g • y = i x⟩ := l n
  exact ⟨g, m, g⁻¹ • x, by simpa [← e], by simp⟩

theorem compl_image_mem_far (i : P →[G] P') {s : Set P} (h : s ∈ far G P) : (i '' sᶜ)ᶜ ∈ far G P' := by
  obtain ⟨K, F, c, f, l⟩ := h
  refine ⟨K, i '' F, c, f.image i, ?_⟩
  rw [compl_compl]; rintro _ ⟨x, n, rfl⟩
  obtain ⟨g, m, y, a, rfl⟩ := l n
  exact ⟨g, m, i y, ⟨y, a, rfl⟩, by simp⟩

theorem frequently_orbit_iff {x : P} : (∃ᶠ y in far G P, y ∈ orbit G x) ↔ ∀ K : Set G, IsCompact K → ∃ g : G, ∀ u ∈ K, u • x ≠ g • x := by
  refine ⟨fun h K c => ?_, fun h n => ?_⟩
  · have : ∀ᶠ y in far G P, y ∉ K • ({x} : Set P) := ⟨K, {x}, c, by simp, fun _ => not_not.1⟩
    obtain ⟨_, ⟨g, rfl⟩, n⟩ := (h.and_eventually this).exists
    exact ⟨g, fun u m e => n ⟨u, m, x, rfl, e⟩⟩
  · obtain ⟨K, c, l⟩ := exists_compact_of_far n x
    obtain ⟨g, h⟩ := h K c
    obtain ⟨u, m, e⟩ := l ⟨mem_orbit x g, by simp⟩
    exact h u m e

theorem GenericPoints.eventually_forall {α : Type*} [Nonempty α] {l : Filter I} {p : I → α → Prop} (h : ∀ x : I → α, ∀ᶠ i in l, p i (x i)) :
    ∀ᶠ i in l, ∀ a, p i a :=
  (h fun i => Classical.epsilon (¬p i ·)).mono fun i h a => by_contra fun n => Classical.epsilon_spec (p := (¬p i ·)) ⟨a, n⟩ h

theorem GenericPoints.exists_limit {𝒰 : Ultrafilter I} {K : Set G} (c : IsCompact K) {u : I → G} (h : ∀ᶠ i in 𝒰, u i ∈ K) :
    ∃ g ∈ K, Tendsto u 𝒰 (𝓝 g) := c.ultrafilter_le_nhds' (𝒰.map u) h

variable (G P P') in
structure Points.Ultra (𝒰 : Ultrafilter I) where
  lim : (I → P) → P'
  surjective : Surjective lim
  lim_smul (g : G) (x) : lim (fun i => g • x i) = g • lim x
  lim_eq_iff {x y} : lim x = lim y ↔ ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in 𝒰, ∃ g ∈ V, g • x i = y i

namespace Points.Ultra

open GenericPoints

variable (G P) in
theorem exists_action (𝒰 : Ultrafilter I) : ∃ (P' : Type) (_ : MulAction G P'), Nonempty (Ultra G P P' 𝒰) := by
  let s : Setoid (I → P) := ⟨fun x y => ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in 𝒰, ∃ g ∈ V, g • x i = y i,
    fun x V n => .of_forall fun i => ⟨1, mem_of_mem_nhds n, one_smul ..⟩,
    fun h V n => (h _ (inv_mem_nhds_one G n)).mono fun i ⟨g, m, e⟩ => ⟨g⁻¹, m, by simp [← e]⟩,
    fun a b V n => by
      obtain ⟨W, w, l⟩ := exists_nhds_one_split n
      filter_upwards [a W w, b W w] with i ⟨g, m, e⟩ ⟨g', m', e'⟩ using ⟨g' * g, l _ m' _ m, by rwa [mul_smul, e]⟩⟩
  have move (u : G) (x y : I → P) (h : s x y) : s (u • x) (u • y) := fun V n =>
    (h _ ((by fun_prop : Continuous fun g => u * g * u⁻¹).tendsto' 1 1 (by simp) n)).mono fun i ⟨g, m, e⟩ => ⟨_, m, by simpa [mul_smul]⟩
  let _ : SMul G (Quotient s) := ⟨fun u => Quotient.map (u • ·) (move u)⟩
  let _ := Quotient.mk_surjective.mulAction (M := G) (Quotient.mk s) fun _ _ => rfl
  exact ⟨Quotient s, inferInstance, ⟨Quotient.mk s, Quotient.mk_surjective, fun _ _ => rfl, Quotient.eq⟩⟩

variable {𝒰 : Ultrafilter I} (Λ : Ultra G P P' 𝒰) {x y : I → P} {u : I → G} {g : G}

theorem lim_congr (h : ∀ᶠ i in 𝒰, x i = y i) : Λ.lim x = Λ.lim y :=
  Λ.lim_eq_iff.2 fun _ n => h.mono fun _ e => ⟨1, mem_of_mem_nhds n, by simpa⟩

theorem lim_smul_of_tendsto (t : Tendsto u 𝒰 (𝓝 g)) (x : I → P) : Λ.lim (fun i => u i • x i) = g • Λ.lim x := by
  rw [← Λ.lim_smul, eq_comm, Λ.lim_eq_iff]; intro V n
  filter_upwards [(t.mul_const g⁻¹).eventually_mem (s := V) (by simpa)] with i m using ⟨_, m, by simp [mul_smul]⟩

theorem exists_smul {K : Set G} (c : IsCompact K) (h : ∀ᶠ i in 𝒰, ∃ g ∈ K, g • x i = y i) :
    ∃ g ∈ K, g • Λ.lim x = Λ.lim y ∧ ∃ u : I → G, Tendsto u 𝒰 (𝓝 g) ∧ ∀ᶠ i in 𝒰, u i ∈ K ∧ u i • x i = y i := by
  obtain ⟨u, h⟩ := h.choice
  obtain ⟨g, m, t⟩ := exists_limit c (h.mono fun _ => And.left)
  exact ⟨g, m, (Λ.lim_smul_of_tendsto t x).symm.trans (Λ.lim_congr (h.mono fun _ => And.right)), u, t, h⟩

def diag : P →[G] P' := ⟨fun x => Λ.lim fun _ => x, fun g _ => Λ.lim_smul g _⟩

theorem diag_apply (x : P) : Λ.diag x = Λ.lim fun _ => x := rfl

theorem diag_injective [LocallyFree G P] : Injective Λ.diag := fun x y e => by
  have h (V n) := eventually_const.1 (Λ.lim_eq_iff.1 e V n)
  obtain ⟨V, n, i⟩ := exists_injOn_smul G P
  obtain ⟨g, m, rfl⟩ := h V n
  obtain rfl | ne := eq_or_ne 1 g
  · simp
  obtain ⟨u, m', e⟩ := h _ (inter_mem n (compl_singleton_mem_nhds ne))
  exact absurd (i x m'.1 m e) m'.2

theorem far_or_diag (x : I → P) : Tendsto x 𝒰 (far G P) ∨ ∃ y, Λ.diag y = Λ.lim x := by
  refine or_iff_not_imp_right.2 fun no s ⟨K, F, c, f, l⟩ => by_contra fun n => no ?_
  obtain ⟨y, -, h⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun y i => ∃ g ∈ K, g • y = x i) f).1 <| by
    filter_upwards [Ultrafilter.eventually_not.2 n] with i n
    obtain ⟨g, m, y, a, e⟩ := l n; exact ⟨y, a, g, m, e⟩
  obtain ⟨g, -, e, -⟩ := Λ.exists_smul c h
  exact ⟨g • y, (map_smul ..).trans e⟩

include Λ in
theorem locallyFree [LocallyFree G P] : LocallyFree G P' := ⟨by
  filter_upwards [(LocallyFree.free (G := G) (P := P)).eventually_nhds] with g h X e
  obtain ⟨x, rfl⟩ := Λ.surjective X
  by_contra ne
  obtain ⟨i, u, m, e⟩ := (Λ.lim_eq_iff.1 ((Λ.lim_smul g x).trans e) _
    ((continuous_mul_const g).tendsto' 1 g (one_mul g) (h.and (eventually_ne_nhds ne)))).exists
  exact m.2 (m.1 (x i) (by rwa [mul_smul]))⟩

include Λ in
theorem points [Points G P] [Complete k] (C : Curve k G P) : Points G P' := by
  obtain ⟨z⟩ := Points.nonempty G (P := P)
  refine { Λ.locallyFree with nonempty := ⟨Λ.diag z⟩, unbounded := Λ.surjective.forall.2 fun x => ?_ }
  obtain t | ⟨y, e⟩ := Λ.far_or_diag x
  · refine frequently_orbit_iff.2 fun K c => ?_
    obtain ⟨V, v, n⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨g, h⟩ := frequently_orbit_iff.1 (Points.unbounded z) _ (v.mul c)
    refine ⟨g, fun u m e => ?_⟩
    rw [← Λ.lim_smul, ← Λ.lim_smul, Λ.lim_eq_iff] at e
    obtain ⟨i, ⟨a, b, e⟩, f⟩ := ((e V n).and (t.eventually (C.eventually_free ((v.mul c).image (continuous_const_mul g⁻¹))))).exists
    have := f _ ⟨_, Set.mul_mem_mul b m, rfl⟩ (by simp [mul_smul, e]) z
    exact h _ (Set.mul_mem_mul b m) (by rwa [mul_smul, inv_smul_eq_iff] at this)
  · exact (tendsto_far_of_injective _ Λ.diag_injective).frequently ((Points.unbounded y).mono fun _ ⟨g, h⟩ => ⟨g, by simp [← h, e]⟩)

variable [Points G P]

structure Lifts (E : I → Divisor G P) (E' : Divisor G P') : Prop where
  tendsto (x : I → P) : Tendsto (fun i => E i (x i)) 𝒰 (𝓝 (E' (Λ.lim x)))
  bounded : ∃ M, ∀ i, ∃ B : Divisor G P, B.mass ≤ M ∧ ∀ x, E i x ≠ 0 → 1 ≤ B x

theorem lifts_zero : Λ.Lifts (fun _ => 0) 0 := ⟨fun _ => tendsto_const_nhds, 0, fun _ => ⟨0, by simp⟩⟩

variable {E A : I → Divisor G P} {E' A' : Divisor G P'}

namespace Lifts

variable {Λ} (e : Λ.Lifts E E') (a : Λ.Lifts A A')
include e

theorem translate (g : G) : Λ.Lifts (fun i => g • E i) (g • E') :=
  ⟨fun x => by simpa [Λ.lim_smul] using e.tendsto fun i => g⁻¹ • x i,
    e.bounded.imp fun M h i => let ⟨B, l, h⟩ := h i; ⟨g • B, by simpa, fun _ => h _⟩⟩

include a in
theorem map₂ (f n c z) : Λ.Lifts (fun i => .map₂ f (E i) (A i) n c z) (.map₂ f E' A' n c z) := by
  obtain ⟨M, h⟩ := e.bounded; obtain ⟨M', h'⟩ := a.bounded
  refine ⟨fun x => (c.tendsto _).comp ((e.tendsto x).prodMk_nhds (a.tendsto x)), M + M', fun i => ?_⟩
  obtain ⟨B, l, h⟩ := h i; obtain ⟨B', l', h'⟩ := h' i
  refine ⟨B + B', by simpa using add_le_add l l', fun x (ne : f (E i x) (A i x) ≠ 0) => ?_⟩
  by_cases o : E i x = 0
  exacts [le_add_of_nonneg_of_le (B.nonneg x) (h' x fun o' => ne (by rw [o, o', z])), le_add_of_le_of_nonneg (h x o) (B'.nonneg x)]

theorem lower (δ : ℝ) : Λ.Lifts (fun i => (E i).lower δ) (E'.lower δ) := e.map₂ e ..

include a

theorem add : Λ.Lifts (fun i => E i + A i) (E' + A') := e.map₂ a ..
theorem sub : Λ.Lifts (fun i => E i - A i) (E' - A') := e.map₂ a ..
theorem sup : Λ.Lifts (fun i => E i ⊔ A i) (E' ⊔ A') := e.map₂ a ..
theorem inf : Λ.Lifts (fun i => E i ⊓ A i) (E' ⊓ A') := e.map₂ a ..

end Lifts

theorem lifts_sum {J : Type*} (s : Finset J) {E : J → I → Divisor G P} {E' : J → Divisor G P'} (h : ∀ a, Λ.Lifts (E a) (E' a)) :
    Λ.Lifts (fun i => ∑ a ∈ s, E a i) (∑ a ∈ s, E' a) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.lifts_zero
  | cons a s _ ih => simpa using (h a).add ih

variable [Points G P']

theorem thin_tendsto : ∀ᶠ α : Profile G in thin G, ∀ x y, Tendsto (fun i => α.about (x i) (y i)) 𝒰 (𝓝 (α.about (Λ.lim x) (Λ.lim y))) := by
  obtain ⟨V, n, inj⟩ := exists_injOn_smul G P; obtain ⟨V', n', inj'⟩ := exists_injOn_smul G P'
  obtain ⟨K, n, l, c⟩ := local_compact_nhds (inter_mem n n')
  filter_upwards [thin_support n] with α s x y
  replace s {u} (p : 0 < α u) := s (subset_tsupport _ p.ne')
  by_cases h : ∀ᶠ i in 𝒰, ∃ g ∈ K, g • x i = y i
  · obtain ⟨g, m, e, u, t, h⟩ := Λ.exists_smul c h
    rw [← e, Divisor.about_eq_single fun _ p => inj' _ (l (s p)).2 (l m).2]
    refine ((α.continuous.tendsto g).comp t).congr' (h.mono fun i h => ?_)
    dsimp; rw [← h.2, Divisor.about_eq_single fun _ p => inj _ (l (s p)).1 (l h.1).1]
  have : α.about (Λ.lim x) (Λ.lim y) = 0 := by_contra fun ne => h <| by
    obtain ⟨u, p, e⟩ := Divisor.about_pos.1 (Divisor.apply_pos.2 ne)
    rw [← Λ.lim_smul, Λ.lim_eq_iff] at e
    exact (e _ (((by fun_prop : Continuous fun g => α (g * u)).tendsto 1).eventually_const_lt (u := 0) (by simpa))).mono
      fun i ⟨g, p, e⟩ => ⟨g * u, s p, by rwa [mul_smul]⟩
  refine tendsto_nhds_of_eventually_eq ((Ultrafilter.eventually_not.2 h).mono fun i n => this ▸ by_contra fun ne => n ?_)
  exact (Divisor.about_pos.1 (Divisor.apply_pos.2 ne)).imp fun _ h => ⟨s h.1, h.2⟩

theorem lifts_about (ψ : Profile G) (x : I → P) : Λ.Lifts (fun i => ψ.about (x i)) (ψ.about (Λ.lim x)) := by
  obtain ⟨φ, one⟩ := ψ.exists_cutoff
  refine ⟨fun y => ?_, φ.mass, fun i => ⟨φ.about (x i), by simp, fun y n => ?_⟩⟩
  · obtain ⟨n, α, g, h, rfl⟩ := ψ.exists_cells Λ.thin_tendsto
    simp only [Divisor.about_sum, Divisor.about_about, Divisor.sum_apply, ← Λ.lim_smul]
    exact tendsto_finsetSum _ fun a _ => (h a).1 _ _
  · obtain ⟨u, p, rfl⟩ := Divisor.about_pos.1 (Divisor.apply_pos.2 n)
    exact one u p ▸ φ.le_about u _

theorem exists_sum (E' : Divisor G P') : ∃ (n : ℕ) (ψ : Fin n → Profile G) (x : Fin n → I → P), ∑ a, (ψ a).about (Λ.lim (x a)) = E' := by
  obtain ⟨n, ψ, X, -, e⟩ := E'.exists_cells univ_mem
  obtain ⟨x, rfl⟩ := Λ.surjective.comp_left X
  exact ⟨n, ψ, x, e⟩

theorem exists_lifts (E' : Divisor G P') : ∃ E, Λ.Lifts E E' ∧ ∀ i, (E i).mass = E'.mass := by
  obtain ⟨n, ψ, x, rfl⟩ := Λ.exists_sum E'
  exact ⟨_, Λ.lifts_sum _ fun a => Λ.lifts_about _ _, by simp⟩

variable {Λ}

omit [Points G P'] in
theorem Lifts.mass_zero (e : Λ.Lifts E 0) : Tendsto (fun i => (E i).mass) 𝒰 (𝓝 0) := by
  have := Points.nonempty G (P := P)
  obtain ⟨M, h⟩ := e.bounded
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by simp), fun ε p => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p M
  filter_upwards [GenericPoints.eventually_forall (p := (E · · ≤ δ)) fun x => (e.tendsto x).eventually_le_const d] with i small
  obtain ⟨B, b, h⟩ := h i
  have : E i ≤ δ • B := Divisor.le_def.2 fun x => by
    by_cases z : E i x = 0
    · exact z ▸ Divisor.nonneg ..
    rw [Divisor.smul_apply, max_eq_left d.le]; nlinarith [h x z, small x]
  have := Divisor.mass_mono this
  rw [Divisor.mass_smul, max_eq_left d.le] at this; nlinarith

theorem Lifts.mass (e : Λ.Lifts E E') : Tendsto (fun i => (E i).mass) 𝒰 (𝓝 E'.mass) := by
  obtain ⟨A, a, m⟩ := Λ.exists_lifts E'
  have := ((tsub_self E' ▸ e.sub a).mass_zero.sub (tsub_self E' ▸ a.sub e).mass_zero).add_const E'.mass
  rw [sub_self, zero_add] at this
  refine this.congr fun i => ?_
  have : E i - A i + A i = A i - E i + E i := by ext x; simp only [Divisor.add_apply, Divisor.sub_apply]; grind
  have := congrArg Divisor.mass this
  simp only [Divisor.mass_add, m] at this; linarith

end Points.Ultra

theorem Curve.exists_ultraPoints [Points G P] [Complete k] (C : Curve k G P) (𝒰 : Ultrafilter I) :
    ∃ (P' : Type) (_ : MulAction G P') (_ : Points G P'), Nonempty (Points.Ultra G P P' 𝒰) :=
  let ⟨P', _, ⟨Λ⟩⟩ := Points.Ultra.exists_action G P 𝒰; ⟨P', _, Λ.points C, ⟨Λ⟩⟩

end Maass
