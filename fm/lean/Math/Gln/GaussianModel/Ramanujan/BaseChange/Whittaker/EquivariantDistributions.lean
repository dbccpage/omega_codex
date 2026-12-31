import Gln.GaussianModel.Ramanujan.BaseChange.Defs

noncomputable section
namespace RamanujanBound.Change.Whittaker
open Filter Topology Function
variable {X A ι : Type} [TopologicalSpace X] {f f' : X → ℂ} {I : Submodule ℂ (X → ℂ)}

variable (X) in
def steps : Submodule ℂ (X → ℂ) where
  carrier := {f | IsStep f}
  add_mem' s t := ⟨s.1.add t.1, s.2.add t.2⟩
  zero_mem' := ⟨.const _, .zero⟩
  smul_mem' z _ s := ⟨s.1.comp (z • ·), s.2.comp_left (smul_zero z)⟩

theorem step_comp (s : IsStep f) (e : X ≃ₜ X) : IsStep fun x => f (e x) := ⟨s.1.comp_continuous e.continuous, s.2.comp_homeomorph e⟩

theorem step_indicator (s : IsLocallyConstant f) {V : Set X} (c : IsClopen V) : IsLocallyConstant (V.indicator f) :=
  (LocallyConstant.indicator ⟨f, s⟩ c).2

theorem compact_support (s : IsStep f) : IsCompact f.support := s.2.of_isClosed_subset (s.1 {0}).isClosed_compl subset_closure

variable (I) in
def Good (V : Set X) : Prop := ∀ f, IsStep f → f.support ⊆ V → f ∈ I

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem good_union : Good I (⋃₀ {V | IsOpen V ∧ Good I V}) := fun f s l => by
  suffices ∃ V, f.support ⊆ V ∧ IsClopen V ∧ Good I V from this.elim fun V h => h.2.2 f s h.1
  refine (compact_support s).induction_on (p := fun S => ∃ V, S ⊆ V ∧ IsClopen V ∧ Good I V)
    ⟨∅, le_rfl, isClopen_empty, fun f _ z => by simp_all⟩ (fun _ _ p ⟨V, q, h⟩ => ⟨V, p.trans q, h⟩) ?_ fun x m => ?_
  · rintro _ _ ⟨V, p, c, g⟩ ⟨W, q, d, h⟩
    refine ⟨V ∪ W, Set.union_subset_union p q, c.union d, fun f s l => ?_⟩
    have t {V} (c : IsClopen V) : IsStep (V.indicator f) := ⟨step_indicator s.1 c, s.2.mono (by simp)⟩
    rw [← V.indicator_self_add_compl f]
    exact add_mem (g _ (t c) Set.support_indicator_subset) (h _ (t c.compl) (by rw [Set.support_indicator]; exact fun x m => (l m.2).resolve_left m.1))
  · obtain ⟨V, ⟨o, g⟩, m⟩ := l m
    obtain ⟨W, c, m, l⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open m o
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (c.2.mem_nhds m), W, le_rfl, c, fun f s p => g f s (p.trans l)⟩

variable [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem mem_of_fixed [AddAction A X] [ContinuousVAdd A X] {χ : A → ℂ} (move : ∀ a f, IsStep f → (fun x => f (a +ᵥ x)) - χ a • f ∈ I)
    {C : Set A} (c : IsCompact C) (ne : ∀ a ∈ C, χ a ≠ 1) (s : IsStep f)
    (fix : ∀ x ∉ ⋃₀ {V | IsOpen V ∧ Good I V}, f x ≠ 0 → ∃ a ∈ C, a +ᵥ x = x) : f ∈ I := by
  classical
  set Ω := ⋃₀ {V | IsOpen V ∧ Good I V}
  have inv (a : A) (x) : a +ᵥ x ∈ Ω → x ∈ Ω := fun ⟨V, ⟨o, g⟩, m⟩ => ⟨(a +ᵥ ·) ⁻¹' V, ⟨o.preimage (by fun_prop), fun f s l => by
    have t : IsStep fun x => f (-a +ᵥ x) := step_comp s (.vadd (-a))
    simpa using add_mem (move a _ t) (I.smul_mem (χ a) (g _ t fun x m => by simpa using l m))⟩, m⟩
  have near : ∀ᶠ a : A in 𝓝 0, ∀ x ∈ f.support, f (a +ᵥ x) = f x := (compact_support s).eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(s.1.comp_continuous continuous_vadd).eventually_eq ((0 : A), x), (s.1.comp_continuous continuous_snd).eventually_eq ((0 : A), x)]
    simp +contextual
  replace near : ∀ᶠ a : A in 𝓝 0, ∀ x, f (a +ᵥ x) = f x := by
    filter_upwards [near, (continuous_neg.tendsto' (0 : A) 0 neg_zero).eventually near] with a p q x
    have := q (a +ᵥ x)
    have := p x
    simp only [neg_vadd_vadd, mem_support] at *
    grind
  obtain ⟨t, l, cover⟩ := c.elim_nhds_subcover (fun b => {a | ∀ x, f ((b - a) +ᵥ x) = f x}) fun b _ =>
    ((continuous_sub_left b).tendsto' b 0 (sub_self b)).eventually near
  have key : ∀ x ∉ Ω, (∀ b : A, f (b +ᵥ x) = 0) ∨ ∃ a ∈ t, ∀ b : A, f (a +ᵥ b +ᵥ x) = f (b +ᵥ x) := fun x m => or_iff_not_imp_left.2 fun h => by
    obtain ⟨b, h⟩ := not_forall.1 h
    obtain ⟨a, k, e⟩ := fix _ (mt (inv b x) m) h
    rw [vadd_comm, vadd_left_cancel_iff] at e
    obtain ⟨a', k, p⟩ := Set.mem_iUnion₂.1 (cover k)
    exact ⟨a', k, fun b => by rw [← p (b +ᵥ x)]; conv_rhs => rw [← e, vadd_comm b, ← add_vadd, sub_add_cancel]⟩
  clear near fix cover
  induction t using Finset.induction generalizing f with
  | empty => exact good_union f s fun x h => by_contra fun m => h (by simpa using (key x m).resolve_right (by simp) 0)
  | insert a t _ ih =>
    rw [Finset.forall_mem_insert] at l
    have := ih (f := (fun x => f (a +ᵥ x)) - f) ((steps X).sub_mem (step_comp s (.vadd a)) s) l.2 fun x m => by
      obtain z | ⟨a', k, e⟩ := key x m
      · exact .inl fun b => by simp [← add_vadd, z]
      obtain rfl | k := Finset.mem_insert.1 k
      · exact .inl fun b => sub_eq_zero.2 (e b)
      exact .inr ⟨a', k, fun b => by simp only [Pi.sub_apply]; rw [vadd_comm a, ← add_vadd a, e, e]⟩
    rw [← I.smul_mem_iff (sub_ne_zero.2 (ne a l.1)), sub_smul, one_smul]
    simpa using sub_mem this (move a f s)

theorem mem_of_step [Countable ι] (τ : ι → A → X → X) (zero : ∀ k x, τ k 0 x = x) (add : ∀ k a b x, τ k (a + b) x = τ k a (τ k b x))
    (cont : ∀ k, Continuous (τ k).uncurry) {χ : ι → A → ℂ} (move : ∀ k a f, IsStep f → (fun x => f (τ k a x)) - χ k a • f ∈ I)
    {C : ι → Set A} (c : ∀ k, IsCompact (C k)) (ne : ∀ k, ∀ a ∈ C k, χ k a ≠ 1) {U : Set X} (o : IsOpen U) (g : Good I U)
    (fix : ∀ x ∉ U, ∃ k, ∃ a ∈ C k, τ k a x = x) (s : IsStep f) : f ∈ I := good_union f s fun x _ => by_contra fun m => by
  set Ω := ⋃₀ {V | IsOpen V ∧ Good I V}
  have : Nonempty ↥Ωᶜ := ⟨x, m⟩
  have : LocallyCompactSpace ↥Ωᶜ := (isOpen_sUnion fun _ h => h.1).isClosed_compl.locallyCompactSpace
  have cl (k) : IsClosed {x | ∃ a ∈ C k, τ k a x = x} := ⟨isOpen_iff_eventually.2 fun x h => by
    simpa using (c k).eventually_forall_of_forall_eventually (x₀ := x) (P := fun x a => τ k a x ≠ x) fun a m =>
      (isOpen_ne_fun ((cont k).comp continuous_swap) continuous_fst).mem_nhds fun e => h ⟨a, m, e⟩⟩
  obtain ⟨k, y, h⟩ := nonempty_interior_of_iUnion_of_closed (X := ↥Ωᶜ) (fun k => (cl k).preimage continuous_subtype_val)
    (Set.iUnion_eq_univ_iff.2 fun x => fix x fun m => x.2 ⟨U, ⟨o, g⟩, m⟩)
  obtain ⟨_, l, ⟨V, o, rfl⟩, m⟩ := mem_interior.1 h
  let _ : AddAction A X := { vadd := τ k, zero_vadd := zero k, add_vadd := add k }
  have : ContinuousVAdd A X := ⟨cont k⟩
  exact y.2 ⟨V, ⟨o, fun f s p => mem_of_fixed (move k) (c k) (ne k) s fun x m h => @l ⟨x, m⟩ (p h)⟩, m⟩

end RamanujanBound.Change.Whittaker
