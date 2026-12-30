import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ThickAmbientSpaces

noncomputable section
namespace FormsAsCovers.Summit.Near
open Finset RamanujanBound Tests.Sec

section
open RamanujanBound.Koszul (d d_d contract d_contract)

theorem exact_change {Λ C M σ τ : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [SMulCommClass C Λ M] [LinearOrder σ] [Fintype σ]
    [LinearOrder τ] [Fintype τ] {N : ℕ → ℕ → Submodule Λ M} {x : σ → C} {y : τ → C} (h : ∀ k, ExactMod y (N · k) ⊥ 0) (rx : ∀ a i, Raises (N a) (x i))
    (ry : ∀ k j, Raises (N · k) (y j))
    (span : ∀ j, ∃ (m : ℕ) (b : σ → M →ₗ[C] M), (∀ i a k, ∀ v ∈ N a (k + 1), b i v ∈ N (a + m) k) ∧ ∀ v, ∑ i, x i • b i v = y j ^ m • v)
    {c : Finset σ → M} (m : ∀ T, c T ∈ N 0 #T) (z : d x c = 0) : ∃ b : _ → M, (∀ T, b T ∈ N 0 #T) ∧ d x b = c := by
  have : SMulCommClass Λ C M := .symm ..
  let D : (Finset σ → M) →ₗ[Λ] Finset σ → M := ⟨⟨d x, map_add _⟩, fun a c => Koszul.d_comp x (DistribSMul.toLinearMap C M a) c⟩
  obtain ⟨F, mem⟩ : ∃ F : ℕ → ℕ → Submodule Λ (Finset σ → M), ∀ {p a c}, c ∈ F p a ↔ ∀ T, c T ∈ N a #T ∧ (p ≤ #T → c T = 0) :=
    ⟨fun p a => .pi .univ fun T => N a #T ⊓ ⨅ _ : p ≤ #T, ⊥, by simp⟩
  have dF {p a c} (m : c ∈ F p a) : D c ∈ F (p + 1) a := mem.2 fun T => ⟨zero_add #T ▸ d_raises (a := 0) (rx a) (fun T => by simpa using (mem.1 m T).1) T,
    fun l => sum_eq_zero fun i k => by simp [(mem.1 m (T.erase i)).2 (by have := card_erase_add_one k; omega)]⟩
  have rF p j : Raises (F p) (y j) := fun a c m => mem.2 fun T => ⟨ry _ j (mem.1 m T).1, fun l => by simp [(mem.1 m T).2 l]⟩
  have comm (u : Finset τ → _) S : D (d y u S) = d y (D ∘ u) S := (congrFun (Koszul.d_comp y (d (M := M) x) u) S).symm
  have cycles p (G : ExactMod y (F p) (fun _ => D.ker) 0) : ExactMod y (F (p + 1)) (fun a => (F p a).map D) 0 := fun a z u m k => by
    choose v mv e using k
    obtain ⟨w, mw, k⟩ := G a z v mv fun S => by rw [LinearMap.mem_ker, comm, show D ∘ v = d y u from funext e, d_d]; rfl
    have m' S := mem.1 (sub_mem (m S) (dF (mw S)))
    have ev (u : Finset τ → Finset σ → M) S T : d y u S T = d y (u · T) S := by simp [Koszul.d_apply]
    have this (T : Finset σ) : ∃ b : Finset τ → M, (∀ S, b S ∈ N (a + #S) #T ∧ (p + 1 ≤ #T → b S = 0)) ∧ ∀ S, (u S - D (w S)) T = d y b S := by
      by_cases l : p + 1 ≤ #T
      · exact ⟨0, by simp, fun S => by rw [(m' S T).2 l, map_zero]; rfl⟩
      refine (h #T a (by simp) ((u - D ∘ w) · T) (fun S => (m' S T).1) fun S => ?_).imp
        fun b h => ⟨fun S => ⟨h.1 S, (absurd · l)⟩, fun S => sub_eq_zero.1 (h.2 S)⟩
      rw [← ev, map_sub, Pi.sub_apply, ← e, ← comm, ← map_sub, LinearMap.mem_ker.1 (k S)]; rfl
    choose b mb e using this
    exact ⟨fun S => (b · S), fun S => mem.2 (mb · S), fun S => ⟨w S, mw S, funext fun T => by rw [Pi.sub_apply, ev, ← e]; simp⟩⟩
  have bounds p (G : ExactMod y (F p) (fun _ => D.ker) 0) {a c} (m : c ∈ F (p + 1) a) (z : d x c = 0) : c ∈ (F p a).map D := by
    have r j : Raises (fun a => (F p a).map D) (y j) := by rintro a _ ⟨c, m, rfl⟩; exact ⟨_, rF p j m, (d x).map_smul ..⟩
    refine (cycles p G).mem (rF _) r a.zero_le m fun j => ?_
    obtain ⟨n, b, k, e⟩ := span j
    refine (r j).mem_tors.2 ⟨n, ∑ i, b i ∘ contract i c, Submodule.sum_mem _ fun i _ => mem.2 fun T => ?_, funext fun T => ?_⟩
    · by_cases l : i ∈ T
      · simp [contract, l]
      have := mem.1 m (insert i T)
      rw [card_insert_of_notMem l] at this
      simp only [Function.comp, contract, l, ite_false]
      exact ⟨k i _ _ _ (zsmul_mem this.1 _), fun l => by simp [this.2 (by omega)]⟩
    have k i : d x (contract i c) T = x i • c T := by simpa [z, contract] using d_contract x i c T
    change d x _ T = _
    simp [Koszul.d_comp, k, e]
  have all p : ExactMod y (F p) (fun _ => D.ker) 0 := by
    induction p with
    | zero => exact fun a _ v m _ => ⟨0, by simp, fun S => by simp [show v S = 0 from funext fun T => (mem.1 (m S) T).2 (by simp)]⟩
    | succ p G => exact fun a z v m k => (cycles p G a z v m fun S => bounds p G (d_raises (rF _) m S) (k S)).imp fun b h =>
        ⟨h.1, fun S => let ⟨c, _, e⟩ := h.2 S; e ▸ d_d x c⟩
  obtain ⟨b, k, rfl⟩ := bounds (Fintype.card σ) (all _) (mem.2 fun T => ⟨m T, fun l => by have := T.card_le_univ; omega⟩) z
  exact ⟨b, (mem.1 k · |>.1), rfl⟩

end

open GaussianFoundations.Laurent Grand.Limit

variable {P L A : Type} [Divisors P] [OpField L] [Ring A] {d r r' : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D U : P → ℝ}
  (V : Nef H → Submodule Lᵐᵒᵖ (ℕ → L)) {u h : Nef H}

theorem exists_sum_chart {x} (h : Y.all.IsChart U x) (c : IsConvex D) {s} (m : s ∈ Y.all.sec (D + (d + 1) • U)) :
    ∃ b : _ → Y.Ring, (∀ i, b i ∈ Y.all.sec (D + d • U)) ∧ ∑ i, (x i).1 * b i = s := by
  obtain ⟨b, m, e⟩ := Y.koszul_of_isChart h c (c := fun T => if T = univ then s else 0) (fun T => by split <;> simp only [*, card_fin, zero_mem])
    (funext fun T => sum_eq_zero fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)])
  refine ⟨fun i => Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem (by simpa [-nsmul_eq_mul] using m (univ.erase i)) _, ?_⟩
  exact (sum_congr rfl fun i _ => mul_smul_comm ..).trans ((congrFun e univ).trans (by simp))

def Shifts (D : P → ℝ) (y : L) : Prop := ∀ ⦃g g' : Nef H⦄, g.1.1 + D ≤ g'.1.1 → ∀ ⦃ξ⦄, ξ ∈ V g → y • ξ ∈ V g'

def differential (x : Fin (r + 1) → L) (c : Finset (Fin (r + 1)) → ℕ → L) (T : Finset (Fin (r + 1))) : ℕ → L := ∑ i ∈ T, Koszul.sign i T • x i • c (T.erase i)

def IsExact (x : Fin (r + 1) → L) (h : Nef H) : Prop :=
  ∀ g c, (∀ T, c T ∈ V (g + #T • h)) → differential x c = 0 → ∃ b : _ → _, (∀ T, b T ∈ V (g + #T • h)) ∧ differential x b = c

variable {V}

theorem IsExact.change (f : A →+* L) {x : Fin (r + 1) → Subring.center A} {y : Fin (r' + 1) → Subring.center A} (e : IsExact V (f <| y ·) u)
    (sx : ∀ i, Shifts V h (f (x i))) (sy : ∀ j, Shifts V u (f (y j)))
    (span : ∀ j, ∃ (m : ℕ) (b : _ → A), (∀ i, Shifts V (m • u.1.1 - h) (f (b i))) ∧ f (∑ i, x i * b i) = f (y j ^ m)) : IsExact V (f <| x ·) h := fun g c m z => by
  let w := Module.compHom (ℕ → L) (f.comp (Subring.center A).subtype)
  have : SMulCommClass (Subring.center A) Lᵐᵒᵖ (ℕ → L) := ⟨fun a => smul_comm (f a)⟩
  have val (a k : ℕ) : (g + k • h + a • u).1.1 = g.1.1 + k • h.1.1 + a • u.1.1 := rfl
  have := exact_change (N := fun a k => V (g + k • h + a • u)) (x := x) (y := y) (c := c) (fun k a _ c m z => ?_)
    (fun a i k _ m => sx i (by rw [val, val]; exact le_of_eq (by module)) m) (fun a j k _ m => sy j (by rw [val, val]; exact le_of_eq (by module)) m)
    (fun j => ?_) (by simpa using m) z
  · simpa only [zero_smul, add_zero] using! this
  · simp only [add_smul, ← add_assoc] at m ⊢
    exact (e _ c m (funext z)).imp fun b h => ⟨h.1, fun T => sub_eq_zero.2 (congrFun h.2 T).symm⟩
  obtain ⟨n, b, s, e⟩ := span j
  refine ⟨n, fun i => ⟨⟨(f (b i) • ·), smul_add _⟩, fun a v => ?_⟩, fun i a k _ m => s i (by rw [val, val]; exact le_of_eq (by module)) m, fun v => ?_⟩
  · exact funext fun _ => (Commute.map (Subring.mem_center_iff.1 a.2 (b i)) f).left_comm _
  · simpa only [map_sum, map_mul, sum_smul, mul_smul] using! congrArg (· • v) e

theorem IsExact.chart {B : Subring Y.Ring} (mem : ∀ {D s}, s ∈ Y.all.sec D → s ∈ B) (f : B →+* L) (shifts : ∀ {D} (s : B), s.1 ∈ Y.all.sec D → Shifts V D (f s))
    {y : Fin (r + 1) → Subring.center Y.Ring} (m : ∀ j, (y j).1 ∈ Y.all.sec u) (e : IsExact V (fun j => f ⟨_, mem (m j)⟩) u) {x} (c : Y.all.IsChart h x)
    (le : h.1.1 ∈ Deg ⟨u.1.1, u.2⟩) : IsExact V (fun i => f ⟨_, mem (Y.mem_of_isChart c i)⟩) h := by
  let cen {D} (x : Subring.center Y.Ring) (m : x.1 ∈ Y.all.sec D) : Subring.center B :=
    ⟨⟨x, mem m⟩, Subring.mem_center_iff.2 fun b => Subtype.ext (Subring.mem_center_iff.1 x.2 b)⟩
  refine IsExact.change f (x := fun i => cen _ (Y.mem_of_isChart c i)) (y := fun j => cen _ (m j)) e (fun i => shifts _ (Y.mem_of_isChart c i))
    (fun j => shifts _ (m j)) fun j => ?_
  obtain ⟨n, k⟩ := (frame Y ⟨u.1.1, u.2⟩).absorbs (-((d + 1) • ⟨_, le⟩))
  obtain ⟨b, sec, e⟩ := exists_sum_chart (D := -((d + 1) • h.1.1) + n • u.1.1) (s := y j ^ n) c k
    (by rw [neg_add_cancel_comm]; exact SetLike.pow_mem_graded (A := Y.all.part H) n (m j))
  exact ⟨n, fun i => ⟨_, mem (sec i)⟩, fun i => shifts _ (Y.sec_le (le_of_eq (by module)) (sec i)), congrArg f (Subtype.ext (by simpa using e))⟩

end FormsAsCovers.Summit.Near
