import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.VirtualLatticeIntegralMaps

noncomputable section
namespace ShtukaTheory.Theta
open Filter Fibre

variable {I : Index} {W : HeightedPlaceSystem} {R M M' : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def sumBoxes (Y : W.Boxes R M) (Y' : W.Boxes R M') : W.Boxes R (M × M') := fun n t =>
  W.move (Res.prod R M M' n).symm.toEquiv (W.oplus (Y n t) (Y' n t))

variable [ElementFunctorNoiseTheory] [StateTheory] {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {φ : W.Fibre I} {n t : I → ℕ}

omit [ElementFunctorNoiseTheory] in
theorem box_sum (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (hn : I.Modulus n) (le : t ≤ n) :
    φ.Box (fun i => sumBoxes (Y i) (Y' i) (n i) (t i)) fun i => (Res.down R (M × M') (n i) (t i)).ker := by
  convert ((l.box n t hn le).oplus (l'.box n t hn le)).move fun i => (Res.prod R M M' (n i)).symm using 2 with i i
  · rfl
  ext x
  obtain ⟨x, rfl⟩ := Res.mk_surjective (R := R) x
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddEquiv.symm_symm, AddEquiv.coe_toAddMonoidHom, Res.prod_mk,
    AddSubgroup.mem_prod, Res.down_mk (le i), Submodule.Quotient.mk_eq_zero, mem_mults_prod]

theorem mem_sum (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (hn : I.Modulus n) (le : t ≤ n) {x} :
    x ∈ φ.N (fun i => sumBoxes (Y i) (Y' i) (n i) (t i)) ↔
      φ.hom (fun i => Res.map (n i) (.fst R M M')) x ∈ φ.N (fun i => Y i (n i) (t i)) ∧
      φ.hom (fun i => Res.map (n i) (.snd R M M')) x ∈ φ.N fun i => Y' i (n i) (t i) := by
  have s := (l.box n t hn le).toState
  have s' := (l'.box n t hn le).toState
  have o := s.oplus s'
  have z := (box_sum l l' hn le).toState
  let e i := (Res.prod R M M' (n i)).symm
  have := s.mem_oplus s' (x := φ.hom (fun i => (e i).symm.toAddMonoidHom) x)
  rw [hom_hom, hom_hom] at this
  refine Iff.trans ⟨(z.mor_iff o).1 (o.move_mor e) x, fun h => ?_⟩ this
  have := (o.mor_iff z).1 (o.mor_move e) _ h
  rwa [hom_hom, hom_ext (f' := fun _ => .id _) (fun i => (e i).apply_symm_apply), hom_id] at this

theorem isLattice_sum (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.IsLattice fun i => sumBoxes (Y i) (Y' i) := by
  have key {n t n' t' : I → ℕ} (hn : I.Modulus n) (le : t ≤ n) (hn' : I.Modulus n') (le' : t' ≤ n') {f : ∀ i, Res R (M × M') (n i) →+ Res R (M × M') (n' i)} {g g'}
      (m : φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y i (n' i) (t' i)) g)
      (m' : φ.Mor (fun i => Y' i (n i) (t i)) (fun i => Y' i (n' i) (t' i)) g')
      (e : ∀ i x, Res.map (n' i) (.fst R M M') (f i x) =
        g i (Res.map (n i) (.fst R M M') x))
      (e' : ∀ i x, Res.map (n' i) (.snd R M M') (f i x) = g' i (Res.map (n i) (.snd R M M') x)) :
      φ.Mor (fun i => sumBoxes (Y i) (Y' i) (n i) (t i)) (fun i => sumBoxes (Y i) (Y' i) (n' i) (t' i)) f := by
    refine ((box_sum l l' hn le).toState.mor_iff (box_sum l l' hn' le').toState).2 fun x hx => ?_
    obtain ⟨a, b⟩ := (mem_sum l l' hn le).1 hx
    have a := ((l.box n t hn le).toState.mor_iff (l.box n' t' hn' le').toState).1 m _ a
    have b := ((l'.box n t hn le).toState.mor_iff (l'.box n' t' hn' le').toState).1 m' _ b
    rw [hom_hom] at a b
    rw [mem_sum l l' hn' le', hom_hom, hom_hom]
    exact ⟨by convert a using 1; exact hom_ext e x, by convert b using 1; exact hom_ext e' x⟩
  refine ⟨fun n t => box_sum l l', fun m a h n t t' hn le le' s => ?_, fun n n' t hn le le' => ?_⟩
  · refine key hn le hn le' (l.smul m a h n t t' hn le le' s) (l'.smul m a h n t t' hn le le' s) ?_ ?_ <;> rintro i ⟨x⟩ <;> rfl
  · exact key hn (le'.trans le) (hn.mono le) le' (l.down n n' t hn le le') (l'.down n n' t hn le le')
      (fun _ _ => (Res.down_map ..).symm) fun _ _ => (Res.down_map ..).symm

theorem mem_ball_sum (l : φ.IsLattice Y) (l' : φ.IsLattice Y') {x τ} : x ∈ φ.ball (fun i => sumBoxes (Y i) (Y' i)) τ ↔
    φ.act (fun _ => .fst R M M') x ∈ φ.ball Y τ ∧ φ.act (fun _ => .snd R M M') x ∈ φ.ball Y' τ := by
  simp only [mem_ball, proj_act, ← forall_and]
  exact forall₅_congr fun n t hn le _ => mem_sum l l' hn le

variable [HeightAverageLaws] [Module.Finite R M] [Module.Finite R M'] {s : I → ℝ}

theorem low_sum (h : W.LowLattice Y s) (h' : W.LowLattice Y' s) : W.LowLattice (fun i => sumBoxes (Y i) (Y' i)) s :=
  ⟨isLattice_sum h.toIsLattice h'.toIsLattice, fun n t a b => ((h.low n t a b).oplus (h'.low n t a b)).move _⟩

theorem exists_copies [Module.Free R M] (h : W.LowLattice Y s) (κ : Type) [Fintype κ] [DecidableEq κ] :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P) (_ : Module.Finite R P) (Z : I → W.Boxes R P)
      (u : κ → M →ₗ[R] P) (v : κ → P →ₗ[R] M), W.LowLattice Z s ∧ (∀ k, (W.generic I).Bdd Y Z (fun _ => u k) 0) ∧
      (∀ k, (W.generic I).Bdd Z Y (fun _ => v k) 0) ∧ ∀ j k x, v j (u k x) = if j = k then x else 0 := by
  have l := h.toIsLattice
  have key (A : Finset κ) : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P) (_ : Module.Finite R P)
      (Z : I → W.Boxes R P) (u : κ → M →ₗ[R] P) (v : κ → P →ₗ[R] M), W.LowLattice Z s ∧
      (∀ k, IsIntegralLatticeMap (W.generic I) Y Z (fun _ => u k) 0) ∧ (∀ k, IsIntegralLatticeMap (W.generic I) Z Y (fun _ => v k) 0) ∧
      ∀ j ∈ A, ∀ k ∈ A, ∀ x, v j (u k x) = if j = k then x else 0 := by
    induction A using Finset.induction with
    | empty => exact ⟨M, _, _, ‹_›, ‹_›, Y, fun _ => .id, fun _ => .id, h, by simp [IsIntegralLatticeMap], by simp [IsIntegralLatticeMap], by simp⟩
    | insert a A _ ih =>
      obtain ⟨P, _, _, _, _, Z, u, v, z, hu, hv, e⟩ := ih
      have m := @fun x τ => mem_ball_sum l z.toIsLattice (x := x) (τ := τ)
      refine ⟨M × P, _, _, inferInstance, inferInstance, _, fun k => if k = a then .inl R M P else .inr R M P ∘ₗ u k,
        fun k => if k = a then .fst R M P else v k ∘ₗ .snd R M P, low_sum h z, fun k τ x hx => ?_, fun k τ x hx => ?_, ?_⟩
      · rw [m, act_act, act_act]
        dsimp only
        split_ifs
        · simpa using hx
        · simpa [← LinearMap.comp_assoc] using hu k τ x hx
      · rw [m] at hx
        dsimp only
        split_ifs
        · simpa using hx.1
        · simpa [act_act] using hv k τ _ hx.2
      · intro j hj k hk x
        by_cases p : j = a <;> by_cases q : k = a
        · simp [p, q]
        · simp [p, q, Ne.symm q]
        · simp [p, q]
        · simpa [p, q] using e j (Finset.mem_of_mem_insert_of_ne hj p) k (Finset.mem_of_mem_insert_of_ne hk q) x
  obtain ⟨P, _, _, _, _, Z, u, v, z, hu, hv, e⟩ := key .univ
  exact ⟨P, _, _, ‹_›, ‹_›, Z, u, v, z, fun k => (hu k).bdd l z.toIsLattice, fun k => (hv k).bdd z.toIsLattice l, by simpa using e⟩

end ShtukaTheory.Theta
