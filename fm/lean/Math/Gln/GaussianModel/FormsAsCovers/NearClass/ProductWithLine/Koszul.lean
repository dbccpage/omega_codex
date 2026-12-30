import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

noncomputable section

namespace FormsAsCovers.Tests.Sec
open Finset RamanujanBound
open RamanujanBound.Koszul (d d_d contract d_contract)

theorem ExactMod.change {Λ C M σ τ : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [SMulCommClass C Λ M] [LinearOrder σ] [Fintype σ]
    [LinearOrder τ] [Fintype τ] {N : ℕ → Submodule Λ M} {x : σ → C} {y : τ → C} (h : ExactMod y N ⊥ 0) (rx : ∀ i, Raises N (x i)) (ry : ∀ j, Raises N (y j))
    (span : ∀ j, ∃ (m : ℕ) (b : σ → M →ₗ[C] M), (∀ i a, ∀ v ∈ N a, b i v ∈ N (a + m)) ∧ ∀ v, ∑ i, x i • b i v = y j ^ (m + 1) • v) : ExactMod x N ⊥ 0 := by
  have : SMulCommClass Λ C M := .symm ..
  let D : (Finset σ → M) →ₗ[Λ] Finset σ → M := ⟨⟨d x, map_add _⟩, fun a c => Koszul.d_comp x (DistribSMul.toLinearMap C M a) c⟩
  obtain ⟨F, mem⟩ : ∃ F : ℕ → ℕ → Submodule Λ (Finset σ → M), ∀ {p a c}, c ∈ F p a ↔ ∀ T, c T ∈ N (a + #T) ∧ (p ≤ #T → c T = 0) :=
    ⟨fun p a => .pi .univ fun T => N (a + #T) ⊓ ⨅ _ : p ≤ #T, ⊥, by simp⟩
  have dF {p a c} (m : c ∈ F p a) : D c ∈ F (p + 1) a := mem.2 fun T => ⟨d_raises rx (mem.1 m · |>.1) T, fun l => sum_eq_zero fun i k => by
    simp [(mem.1 m (T.erase i)).2 (by have := card_erase_add_one k; omega)]⟩
  have rF p j : Raises (F p) (y j) := fun a c m => mem.2 fun T => ⟨add_right_comm a #T 1 ▸ ry j (mem.1 m T).1, fun l => by simp [(mem.1 m T).2 l]⟩
  have comm (u : Finset τ → _) S : D (d y u S) = d y (D ∘ u) S := (congrFun (Koszul.d_comp y (d (M := M) x) u) S).symm
  have cycles p (G : ExactMod y (F p) (fun _ => D.ker) 0) : ExactMod y (F (p + 1)) (fun a => (F p a).map D) 0 := fun a z u m k => by
    choose v mv e using k
    obtain ⟨w, mw, k⟩ := G a z v mv fun S => by rw [LinearMap.mem_ker, comm, show D ∘ v = d y u from funext e, d_d]; rfl
    have m' S := mem.1 (sub_mem (m S) (dF (mw S)))
    have ev (u : Finset τ → Finset σ → M) S T : d y u S T = d y (u · T) S := by simp [Koszul.d_apply]
    have this (T : Finset σ) : ∃ b : Finset τ → M, (∀ S, b S ∈ N (a + #S + #T) ∧ (p + 1 ≤ #T → b S = 0)) ∧ ∀ S, (u S - D (w S)) T = d y b S := by
      by_cases l : p + 1 ≤ #T
      · exact ⟨0, by simp, fun S => by rw [(m' S T).2 l, map_zero]; rfl⟩
      refine (h (a + #T) (by simp) ((u - D ∘ w) · T) (fun S => add_right_comm a #S #T ▸ (m' S T).1) fun S => ?_).imp
        fun b h => ⟨fun S => ⟨add_right_comm a #T #S ▸ h.1 S, (absurd · l)⟩, fun S => sub_eq_zero.1 (h.2 S)⟩
      rw [← ev, map_sub, Pi.sub_apply, ← e, ← comm, ← map_sub, LinearMap.mem_ker.1 (k S)]; rfl
    choose b mb e using this
    exact ⟨fun S => (b · S), fun S => mem.2 (mb · S), fun S => ⟨w S, mw S, funext fun T => by rw [Pi.sub_apply, ev, ← e]; simp⟩⟩
  have bounds p (G : ExactMod y (F p) (fun _ => D.ker) 0) {a c} (m : c ∈ F (p + 1) a) (z : d x c = 0) : c ∈ (F p a).map D := by
    have r j : Raises (fun a => (F p a).map D) (y j) := by rintro a _ ⟨c, m, rfl⟩; exact ⟨_, rF p j m, (d x).map_smul ..⟩
    refine (cycles p G).mem (rF _) r a.zero_le m fun j => ?_
    obtain ⟨n, b, k, e⟩ := span j
    refine (r j).mem_tors.2 ⟨n + 1, ∑ i, b i ∘ contract i c, Submodule.sum_mem _ fun i _ => mem.2 fun T => ?_, funext fun T => ?_⟩
    · by_cases l : i ∈ T
      · simp [contract, l]
      have := mem.1 m (insert i T)
      rw [card_insert_of_notMem l] at this
      simp only [Function.comp, contract, l, ite_false]
      exact ⟨(show a + (#T + 1) + n = a + (n + 1) + #T by omega) ▸ k i _ _ (zsmul_mem this.1 _), fun l => by simp [this.2 (by omega)]⟩
    have k i : d x (contract i c) T = x i • c T := by simpa [z, contract] using d_contract x i c T
    change d x _ T = _
    simp [Koszul.d_comp, k, e]
  have all p : ExactMod y (F p) (fun _ => D.ker) 0 := by
    induction p with
    | zero => exact fun a _ v m _ => ⟨0, by simp, fun S => by simp [show v S = 0 from funext fun T => (mem.1 (m S) T).2 (by simp)]⟩
    | succ p G => exact fun a z v m k => (cycles p G a z v m fun S => bounds p G (d_raises (rF _) m S) (k S)).imp fun b h =>
        ⟨h.1, fun S => let ⟨c, _, e⟩ := h.2 S; e ▸ d_d x c⟩
  intro a _ c m z
  obtain ⟨b, k, rfl⟩ := bounds (Fintype.card σ) (all _) (mem.2 fun T => ⟨m T, fun l => by have := T.card_le_univ; omega⟩) (funext z)
  exact ⟨b, (mem.1 k · |>.1), fun _ => sub_self _⟩

open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter
variable {K E E' P : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {r r' : ℕ} {X : Variety K E r} {Y : Variety K E' r'} {e : E →+ E'}

theorem map_diag {F : Type} [OpField F] (f : K →ₒ F) (x) : UltraPower.map late f (.diag late x) = .diag late (f x) :=
  show UltraPower.map late f (.mk late fun _ => x) = .mk late fun _ => f x by simp

def pullCen (f : X.Hom Y.toPads e) (x : Cen X) : Cen Y := ⟨UltraPower.map late f.hom x, Subring.mem_center_iff.2 fun _ =>
  (Apart.commute (.of_fixed fun g => by rw [← map_smul, Near.Lift.fixed_of_central x.2])).symm⟩

theorem IsParams.pull {L x Q} (h : IsParams X L x) (f : X.Hom Y.toPads e) (l : IsPolytope L) (q : IsPolytope Q) :
    ExactMod (pullCen f <| x ·) (fun a => Y.Γ (Q + a • fun G => L (G.comp e))) ⊥ 0 := by
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 l
  let : LinearOrder s := .lift' _ s.equivFin.injective
  set L' := fun G : Val E' => L (G.comp e)
  have up {z : Cen Y} (m : z.1 ∈ Y.𝒜 L') : Raises (fun a => Y.Γ (Q + a • L')) z := fun a v h => Y.Γ_mono (le_of_eq (by module)) (m _ v h)
  refine ExactMod.change (y := fun φ : s => cenUnit Y (e φ)) (fun a _ c m z => ?_) (fun i => up (f.mem (h.mem i))) (fun φ => up (Y.unit_mem fun G => le φ φ.2 (G.comp e))) fun φ => ?_
  · have eq (T : Finset s) : 0 + (Q + a • L') + ∑ _ ∈ T, L' = Q + (a + #T) • L' := by rw [sum_const]; module
    obtain ⟨b, k, rfl⟩ := (exactFrom Y).koszul (cenUnit Y) (fun φ P _ v m => Y.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := fun φ : s => e φ) (fun _ => l.comp e)
      (fun φ G => le φ φ.2 (G.comp e)) (fun G => let ⟨φ, m, k⟩ := ge (G.comp e); ⟨⟨φ, m⟩, k.ge⟩) (q.add ((l.comp e).nsmul a)) (c := c)
      (fun T => Y.Γ_mono (eq T).ge (m T)) (funext z)
    exact ⟨b, fun T => Y.Γ_mono (eq T).le (k T), by simp⟩
  obtain ⟨b, m, eq⟩ := X.exists_solution (g := fun (_ : Unit) i => x i) (a := fun _ => X.unit ((r + 1) • φ.1)) (D := fun _ => r • L) <| .of_forall fun n ξ k =>
    (h.onto (X.isPolytope_narrow n) (add_comm ((r + 1) • L) _ ▸ X.unit_mem (fun G => (map_nsmul ..).trans_le (nsmul_le_nsmul_right (le φ φ.2 G) _)) _ ξ k)).imp
      fun _ h => ⟨add_comm (r • L) _ ▸ h.1, fun _ => h.2⟩
  refine ⟨r, fun i => ⟨⟨(UltraPower.map late f.hom (b i) • ·), smul_add _⟩, fun c v => ?_⟩,
    fun i a v k => Y.Γ_mono (le_of_eq (show r • L' + (Q + a • L') = _ by module)) (f.mem (m i) _ v k), fun v => ?_⟩
  · exact (smul_smul _ c.1 v).trans (by rw [Subring.mem_center_iff.1 c.2, mul_smul]; rfl)
  have u : UltraPower.map late f.hom (X.unit φ) = Y.unit (e φ) := by rw [Pads.unit_eq, map_diag, f.x]; rfl
  have := congrArg (UltraPower.map late f.hom · • v) (eq ())
  simp only [map_sum, map_mul, sum_smul, mul_smul, AddChar.map_nsmul_eq_pow, map_pow, u] at this
  exact this

open MulOpposite in
theorem exact_limΓ {T : Tower K r' P} {Q L : T.Deg} {x : ∀ n, Fin (r + 1) → Cen (T.X n)} (h : ∀ n, ExactMod (x n) (fun a => (T.X n).Γ (Q n + a • L n)) ⊥ 0)
    {c : Finset (Fin (r + 1)) → T.AmbientModule₃} (m : ∀ S, c S ∈ T.limΓ (Q + #S • L)) (z : d (fun i => Tower.scalar (x · i)) c = 0) :
    ∃ b : _ → T.AmbientModule₃, (∀ S, b S ∈ T.limΓ (Q + #S • L)) ∧ d (fun i => Tower.scalar (x · i)) b = c := by
  have ev (c : _ → ∀ n, (T.X n).Amb) S : d (fun i => Tower.scalar (x · i)) (ModuleUltraproduct.mk (Values K) ∘ c) S = ModuleUltraproduct.mk _ fun n => d (x n) (c · n) S := by
    simp only [Koszul.d_apply, ← Finset.sum_fn, map_sum]
    exact sum_congr rfl fun i _ => ((ModuleUltraproduct.mk (Values K)).map_zsmul _ fun n => (x n i).1 • c (S.erase i) n).symm
  choose y m e using m
  obtain rfl : ModuleUltraproduct.mk _ ∘ y = c := funext e
  obtain ⟨a, o, k⟩ := ModuleUltraproduct.exists_one_all (V := Values K) (x := fun S n => d (x n) (y · n) S) (X := fun _ _ => ⊥) fun S => by rw [← ev, z]; exact zero_mem _
  choose b mb w using fun n => h n 0 le_rfl (op (a n) • y · n) (fun S => Submodule.smul_mem _ _ (by rw [zero_add]; exact m S n))
    fun S => (map_koszul (DistribSMul.toAddMonoidHom (T.X n).Amb (op (a n))) (x := x n) (y := x n) (fun i v => (smul_comm (x n i).1 _ v).symm) (y · n) S).symm.trans (k n S)
  exact ⟨ModuleUltraproduct.mk _ ∘ fun S => (b · S), fun S => ⟨_, fun n => by simpa only [zero_add] using! mb n S, rfl⟩,
    funext fun S => (ev ..).trans (.trans (congrArg _ (funext fun n => (sub_eq_zero.1 (w n S)).symm)) (ModuleUltraproduct.mk_smul_one o))⟩

end FormsAsCovers.Tests.Sec
