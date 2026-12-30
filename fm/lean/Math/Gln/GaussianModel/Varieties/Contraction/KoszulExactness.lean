import Gln.GaussianModel.Varieties.Contraction.FixedCoordinates
import Gln.GaussianModel.Varieties.Fibre.FormalJets.OmegaSequence

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset Local Local.Value
open Jets (kos kos_apply Idx)

variable {A Λ σ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [Fintype σ] [LinearOrder σ]

theorem exists_contraction {P : Type} [AddCommGroup P] [Module A P] [Module.Finite A P] [IsTorsionFree A P] (d : End A P) (h : d.ker = d.range) :
    ∃ k : End A P, ∀ p, d (k p) + k (d p) = p := by
  obtain ⟨s, e⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  replace e p : d (s p) = p := congr($e p)
  refine ⟨s ∘ₗ (.id - s ∘ₗ d.rangeRestrict).codRestrict _ fun p => h.le (by simp [e]), fun p => ?_⟩
  have : d.rangeRestrict (d p) = 0 := Subtype.ext (h.ge ⟨p, rfl⟩)
  simp only [LinearMap.comp_apply, e]
  exact (congrArg (_ + s ·) (Subtype.ext (by simp [this]))).trans (sub_add_cancel p (s (d.rangeRestrict p)))

section
variable {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)]
  {𝔣 : G.Frame} [G.Has 𝔣] {𝒯 : Bounds A T} {Q : G.Value Λ} {N : Submodule Λ Q}

variable (𝔣 𝒯) in
def IsPiece (E : ∀ i, Set (P i)) : Prop := ∃ (β : G.I → Idx) (_ : Based 𝔣 𝒯 E β) (C : ℝ), ∀ i, Fintype.card (β i) ≤ C * Fintype.card (𝔣.w i)

theorem IsPiece.exists_coords {E : ∀ i, Set (P i)} (h : IsPiece 𝔣 𝒯 E) : ∃ (n : ℕ) (v : Fin n → Vec P 𝔣 𝒯) (l : Fin n → Cov P 𝔣), (∀ j i u, (v j).1 i u ∈ Submodule.span A (E i)) ∧
    ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), ∀ s ∈ Q.part 𝔣 𝒯 E, ∑ j, Q.pure (v j) (Q.eval (l j) s) = s :=
  have ⟨_, b, C, l⟩ := h
  ⟨⌈C⌉₊, b.exists_coords fun i => by rify; grw [l, ← Nat.le_ceil]⟩

theorem IsPiece.exists_push {E E' : ∀ i, Submodule A (P i)} (h : IsPiece 𝔣 𝒯 fun i => (E i : Set (P i))) (k : IsPiece 𝔣 𝒯 fun i => (E' i : Set (P i))) (f : ∀ i, End A (P i))
    (le : ∀ i, ∀ p ∈ E i, f i p ∈ E' i) (st : Q.Stable N) {s} (m : s ∈ Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 (E ·)) :
    ∃ t ∈ Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 (E' ·), ∀ l, Q.eval l t = Q.eval (fun i u => l i u ∘ₗ f i) s := by
  obtain ⟨n, v, l, mem, e⟩ := h.exists_coords
  obtain ⟨_, b, -⟩ := k
  refine ⟨∑ j, Q.pure (b.vector fun i k u => b.cov i k (f i ((v j).1 i u))) (Q.eval (l j) s), sum_mem fun j _ => pure_mem st (mem_sub.1 m.1 _)
    fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.mem i k)), fun k => ?_⟩
  conv_rhs => rw [← e Q s m.2]
  simp only [map_sum, eval_pure]
  simp only [Based.vector, fun j i u => b.sum i _ (le i _ (Submodule.span_eq (E i) ▸ mem j i u))]; rfl

theorem exists_kos_eq {T : Type} [CommRing T] [Algebra A T] [∀ i, Module T (P i)] [∀ i, IsScalarTower A T (P i)] {𝒯 : Bounds A fun _ : G.I => T}
    [∀ i, IsTorsionFree A (P i)] {E : Finset σ → ∀ i, Submodule A (P i)} (piece : ∀ U, IsPiece 𝔣 𝒯 fun i => (E U i : Set (P i))) {x : G.I → σ → T}
    (has : ∀ j, 𝒯.Has (x · j)) (mem : ∀ i U, ∀ j ∈ U, ∀ p ∈ E (U.erase j) i, x i j • p ∈ E U i)
    (ex : ∀ i (c : Finset σ → _), (∀ U, c U ∈ E U i) → Koszul.d (x i) c = 0 → ∃ b : Finset σ → _, (∀ U, b U ∈ E U i) ∧ Koszul.d (x i) b = c) (st : Q.Stable N) :
    letI y j := ((Q.toMod.tens P 𝔣 𝒯).comap (Bounds.right ..)).smul (x · j)
    letI C := Submodule.pi .univ fun U => Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 (E U ·)
    C ⊓ (kos y).ker ≤ C.map (kos y) := by
  have con i : ∃ k : End A (Finset σ → P i), (∀ c U, k c U ∈ E U i) ∧ ∀ c, (∀ U, c U ∈ E U i) → Koszul.d (x i) (k c) + k (Koszul.d (x i) c) = c := by
    choose β b _ using piece
    let C := Submodule.pi .univ (E · i)
    let π : (Finset σ → P i) →ₗ[A] C := .codRestrict _ (.pi fun U => (∑ k, ((b U).cov i k).smulRight ((b U).vec i k)) ∘ₗ .proj U) fun c U _ => by
      simpa using sum_mem fun k _ => Submodule.smul_mem _ _ ((b U).mem i k)
    have e (c : C) : π c = c := Subtype.ext (funext fun U => (LinearMap.sum_apply ..).trans ((b U).sum i _ (c.2 U trivial)))
    have : Module.Finite A C := .of_fg (Submodule.fg_pi fun U => (Submodule.fg_span (Set.finite_range ((b U).vec i))).of_le
      fun p m => (Submodule.mem_span_range_iff_exists_fun A).2 ⟨_, (b U).sum i p m⟩)
    let d : End A C := ((Koszul.d (x i)).restrictScalars A).restrict fun c m U _ => sum_mem fun j n => zsmul_mem (mem i U j n _ (m _ trivial)) _
    obtain ⟨k, h⟩ := exists_contraction d (le_antisymm (fun (c : C) z => (ex i c (c.2 · trivial) (congrArg Subtype.val z)).elim fun b m => ⟨⟨b, fun U _ => m.1 U⟩, Subtype.ext m.2⟩)
      fun _ ⟨c, e⟩ => e ▸ Subtype.ext (Koszul.d_d ..))
    exact ⟨C.subtype ∘ₗ k ∘ₗ π, fun c U => (k _).2 U trivial, fun c m => by
      lift c to C using fun U _ => m U
      exact (congrArg₂ (fun a b => (d (k a) + k b).1) (e c) (e (d c))).trans congr($(h c))⟩
  choose k mk eq using con
  rintro c ⟨m, z : _ = _⟩
  choose t mt ev using fun U V => (piece V).exists_push (piece U) (fun i => .proj U ∘ₗ k i ∘ₗ .single A (fun _ => P i) V) (fun i _ _ => mk i _ U) st (m V trivial)
  let Φ : (∀ i, 𝔣.w i → Dual A (Finset σ → P i)) →+ Q := ∑ V, (evalHom (c V)).comp (.mk' (fun l i u => l i u ∘ₗ .single A (fun _ => P i) V) fun _ _ => rfl)
  have hΦ l : Φ l = ∑ V, evalHom (c V) fun i u => l i u ∘ₗ .single A (fun _ => P i) V := AddMonoidHom.finsetSum_apply ..
  have ko (s : Finset σ → _) (f : ∀ i, End A (Finset σ → P i)) (h : ∀ U l, Q.eval l (s U) = Φ fun i u => l i u ∘ₗ .proj U ∘ₗ f i) U l :
      Q.eval l (kos (fun j => ((Q.toMod.tens P 𝔣 𝒯).comap (Bounds.right ..)).smul (x · j)) s U) = Φ fun i u => l i u ∘ₗ .proj U ∘ₗ (Koszul.d (x i)).restrictScalars A ∘ₗ f i := by
    rw [kos_apply, map_sum]
    refine (sum_congr rfl fun j _ => (map_zsmul ..).trans ((congrArg _ ((Q.eval_smul (has j) ..).trans (h ..))).trans (map_zsmul Φ ..).symm)).trans ((map_sum ..).symm.trans ?_)
    exact congrArg Φ (funext₂ fun i u => LinearMap.ext fun _ => by simp [Koszul.d_apply])
  have one U l : Q.eval l (c U) = Φ fun i u => l i u ∘ₗ .proj U ∘ₗ .id := by
    rw [hΦ, Fintype.sum_eq_single U fun V n => (congrArg _ (by ext; simp [n.symm])).trans (map_zero _)]; exact congrArg (evalHom _) (by ext; simp)
  refine ⟨fun U => ∑ V, t U V, fun U _ => sum_mem fun V _ => mt U V, funext fun U => Tens.ext fun l => ?_⟩
  have zero V := (ko c _ one V fun i u => l i u ∘ₗ .proj U ∘ₗ k i ∘ₗ .single A (fun _ => P i) V).symm.trans (c := 0) (by rw [z]; exact map_zero _)
  refine (ko _ k (fun U l => by simp only [map_sum, ev, hΦ]; rfl) U l).trans (.trans ?_ (one U l).symm)
  rw [← sub_eq_zero, ← add_zero (_ - _)]
  nth_rw 1 [← sum_eq_zero fun V (_ : V ∈ univ) => zero V, ← map_sum, ← map_sub, ← map_add, hΦ]
  refine sum_eq_zero fun V _ => mem_part.1 (m V trivial).2 _ fun i u p n => ?_
  have := congrArg (fun c => l i u (c U)) (eq i (Pi.single V p) fun W => by rw [Pi.single_apply]; split; exacts [‹W = V› ▸ n, zero_mem _])
  rw [← univ_sum_single (Koszul.d _ (Pi.single V p))] at this
  simpa [sub_add_eq_add_sub, sub_eq_zero] using this

end

theorem Axes.dfc_eq_zero_of_koszul_exact [BigLength Λ] {M : Type} [AddCommGroup M] [Module Λ M] {N : ℤ → Submodule Λ M} [∀ g, FinLen Λ (N g)] {x : σ → End Λ M} (a : Axes N x fun _ => 1) {g}
    (h : Submodule.pi .univ (fun U : Finset σ => N (g + #U)) ⊓ (kos x).ker ≤ (Submodule.pi .univ fun U : Finset σ => N (g + #U)).map (kos x)) : koszulHomologyLength₄ N x (fun _ => 1) g = 0 :=
  a.defect_eq₂.trans (exc_eq_zero_of_le₂ (by simpa only [Contract.chains, sum_const, nsmul_one] using h))

namespace Layout
variable {S : Blocks} (X : Variety A) [e : Embedded X S] [base : Jets.Base X] (L : Layout S G)

theorem isPiece (c : ℚ) : IsPiece L.frame (e.bounds L.u) fun i => (X.deg (e.degree fun k => ⌈c * L.u i k⌉) : Set X.A) :=
  have ⟨C, h⟩ := exists_based X c; have ⟨β, b, l⟩ := h L; ⟨β, b, C, l⟩

theorem eventually_exact : ∀ᶠ a : ℤ in .atTop, ∀ {G : Local A} (L : Layout S G) {Λ : Type} [Ring Λ] (Q : G.Value Λ) N, Q.Stable N →
    letI C := Submodule.pi .univ fun U : Finset _ => L.top X Q N (a + #U : ℤ)
    C ⊓ (kos (L.axes X (L.sec X Q))).ker ≤ C.map (kos (L.axes X (L.sec X Q))) := by
  obtain ⟨n, h⟩ := (Jets.eventually_goodFrom X X.O).exists
  filter_upwards [Filter.eventually_ge_atTop (n : ℤ)] with a l G L Λ _ Q N st
  have := base.flat
  refine exists_kos_eq (P := fun _ => X.A) (x := fun i => (e.axes (L.u i)).val) (fun U => L.isPiece X _) (L.has_axis' X) (fun i U j m p n => ?_) (fun i c m z => ?_) st
  · exact X.mul_mem (L.axis_mem X j i) n (by rw [degree_int, degree_int, ← card_erase_add_one m]; module)
  · simp only [degree_int] at m ⊢
    obtain ⟨b, rfl⟩ := Int.le.dest l
    simp only [add_smul, natCast_zsmul] at m ⊢
    exact Fibre.exists_koszul (M := X.O) (e.axes _) (fun k => by simpa only [add_assoc, e.unit_plus, e.unit_times] using! h _ (L.pos i) (b • L.u i + k • L.u i)) m z

end Layout
end GaussianVarieties.Contract
