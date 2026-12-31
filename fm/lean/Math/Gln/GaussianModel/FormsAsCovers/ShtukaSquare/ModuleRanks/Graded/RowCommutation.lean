import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SheafRelations

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {R R' 𝔻 Λ W κ : Type} [Sections R] [Ring R'] [AddCommGroup 𝔻] [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype κ] (G : Gauge Λ)
  (const : consts R →+* Module.End Λ W) {𝓢 : Graded 𝔻 R'} {π π' : 𝔻 → 𝔻 → R' → consts R} {A B : Set (𝔻 × R')} {E : 𝔻} {f : κ → R'}

variable (κ) in
abbrev free' (π : 𝔻 → 𝔻 → R' → consts R) : SubquotientModule₂ 𝔻 R' Λ := ⟨κ → W, fun a b s => (const (π a b s)).compLeft κ, ⊤, ⊥⟩

def rowOf (π : 𝔻 → 𝔻 → R' → consts R) (E : 𝔻) (f : κ → R') (Z : 𝔻 → Submodule Λ (κ → W)) (D : 𝔻) : Submodule Λ W := (Z (D - E)).map (lin const fun i => π (D - E) D (f i))

theorem row_ideal (h : IsRep 𝓢 π) (mem : ∀ i, f i ∈ 𝓢.sec E) (a : ∀ p ∈ A, p ∈ 𝓢.all ∧ ∀ i, Commute (f i) p.2) (Z D) :
    rowOf const π E f ((free' κ const π).ideal A Z) D = (SubquotientModule₂.free const π).ideal A (rowOf const π E f Z) D := by
  simp only [rowOf, SubquotientModule₂.ideal, Submodule.map_iSup, ← map_comp, sub_right_comm D E]
  refine biSup_congr fun p m => congrArg (map · _) (LinearMap.ext fun w => (lin_right ..).symm.trans (.trans ?_ (lin_left ..).symm))
  congr 2; ext1 i
  have k : p.2 ∈ 𝓢.sec p.1 := (a p m).1
  rw [← h.mul (by simpa using mem i) (by simpa), ← h.mul (by simpa) (by simpa using mem i), ((a p m).2 i).eq]

theorem row_le (h : IsRep 𝓢 π) (mem : ∀ i, f i ∈ 𝓢.sec E) (a : ∀ p ∈ A, p ∈ 𝓢.all ∧ ∀ i, Commute (f i) p.2) (b : ∀ p ∈ B, p ∈ 𝓢.all ∧ ∀ i, Commute (f i) p.2) (U Z D) :
    G ((SubquotientModule₂.free const π).ideal A (rowOf const π E f U) D) ((SubquotientModule₂.free const π).ideal B ⊤ D ⊔ (SubquotientModule₂.free const π).ideal A (rowOf const π E f Z) D) ≤
      G ((free' κ const π).ideal A U (D - E)) ((free' κ const π).ideal B U (D - E) ⊔ (free' κ const π).ideal A Z (D - E)) := by
  refine le_trans (G.mono (row_ideal const h mem a U D).ge ?_) (G.map_le ..)
  rw [Submodule.map_sup]
  exact sup_le_sup ((row_ideal const h mem b U D).trans_le (SubquotientModule₂.ideal_mono subset_rfl le_top)) (row_ideal const h mem a Z D).le

theorem trade (h : IsRep 𝓢 π) (mem : ∀ i, f i ∈ 𝓢.sec E) {σ g F E' F'} {z : κ → R'} (mσ : σ ∈ 𝓢.sec F) (mz : ∀ i, z i ∈ 𝓢.sec E') (mg : g ∈ 𝓢.sec F') (e : E' + F' = E + F) (D v) :
    lin const (fun i => π (D - E) D (f i) * π (D - E - F) (D - E) σ) v = lin const (fun i => π (D - E') D (z i)) (const (π (D - E' - F') (D - E') g) <| v ·) +
      lin const (fun i => π (D - (E + F)) D (f i * σ - z i * g)) v := by
  rw [← lin_right]; simp only [lin_apply, ← Finset.sum_add_distrib, ← LinearMap.add_apply, ← map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h.mul (by simpa using mem i) (by simpa), ← h.mul (by simpa using mz i) (by simpa), sub_sub, sub_sub, e,
    h.map_sub (by simpa using 𝓢.mul_mem (mem i) mσ) (by simpa [e] using 𝓢.mul_mem (mz i) mg), add_sub_cancel]

set_option maxHeartbeats 800000 in
open GaussianFoundations.TestsBoundedBy (even odd) in
theorem stable_ideal {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : True.Polarised K Unit d} {ν τ 𝓡 π 𝔞} {const : consts X.Lim →+* Module.End Λ W} (h : IsModel X ν τ 𝓡 π)
    (full : HasConsts 𝓡) {U : Submodule Λ (κ → W)} (shut : IsConstantStable const U) (sub : 𝔞 ⊆ 𝓡.all) :
    (onU const π even U ⊥).Stable 𝓡 ((onU const π (odd.trans odd) U ⊥).ideal 𝔞 fun _ => U) := fun a b s m =>
  (SubquotientModule₂.ideal_le_iff (N := onU const π (odd.trans odd) U ⊥) (A := fun _ => U) (t := a) (𝔞 := 𝔞) 
    (W := .comap ((const (π a b (moveHom even s))).compLeft κ) ((onU const π (odd.trans odd) U ⊥).ideal 𝔞 (fun _ => U) b))).2 fun p k v x => by
    have m' : s ∈ 𝓡.sec (b - p.1 - (a - p.1)) := by simpa
    refine Set.mem_of_eq_of_mem (x := (const (π a b (moveHom even s))).compLeft κ _) (funext fun i => ?_)
      (SubquotientModule₂.mem_ideal (N := onU const π (odd.trans odd) U ⊥) (t := b) (A := fun _ => U) k rfl (shut (model_ev h full m') v x))
    simp only [LinearMap.compLeft_apply, Function.comp, ← Module.End.mul_apply, ← map_mul]
    rw [← h.isRep.mul (full.move _ m) (full.move _ (Graded.mem_sub (sub k) a)), ← h.isRep.mul (s' := Grand.Variety.ev s) (full.move _ (Graded.mem_sub (sub k) b)) (full.move _ m'),
      moveHom_odd, ← (Grand.Variety.commute_evenEmbedding_oddEmbedding s _).eq]; rfl

theorem ideal_iSup {ι : Sort*} (N : SubquotientModule₂ 𝔻 R' Λ) (Z : ι → 𝔻 → Submodule Λ N.V) (D) : N.ideal A (fun D => ⨆ i, Z i D) D = ⨆ i, N.ideal A (Z i) D := by
  simp only [SubquotientModule₂.ideal, Submodule.map_iSup]; exact (iSup_congr fun _ => iSup_comm).trans iSup_comm

theorem ideal_conj (k : 𝔻 → consts R) (e : ∀ p ∈ A, ∀ D, k D * π' (D - p.1) D p.2 = π (D - p.1) D p.2 * k (D - p.1)) (Z D) :
    ((SubquotientModule₂.free const π').ideal A Z D).map (const (k D)) = (SubquotientModule₂.free const π).ideal A (fun D => (Z D).map (const (k D))) D := by
  simp only [SubquotientModule₂.ideal, Submodule.map_iSup, ← map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  exact biSup_congr fun p m => by rw [e p m]

theorem ideal_le_of {N : SubquotientModule₂ 𝔻 R' Λ} {Z} (h : N.Stable 𝓢 Z) (sub : A ⊆ 𝓢.all) (D) : N.ideal A Z D ≤ Z D := SubquotientModule₂.ideal_le_iff.2 fun _ m => h (Graded.mem_sub (sub m) D)

end FormsAsCovers.Blur.ModuleRanks.Layer
