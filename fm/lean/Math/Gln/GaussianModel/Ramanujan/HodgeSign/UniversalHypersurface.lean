import Gln.GaussianModel.Ramanujan.HodgeSign.Cylinder
import Gln.GaussianModel.Ramanujan.HodgeSign.String
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.ContractionExactness

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {σ : Type} [Fintype σ] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {ρ : Representation ℂ Γ M} {C : X.Covering Γ}

theorem chern_pow_system (T : X.System σ) (t : C.Test ρ) : (chern T.deg ^ Fintype.card σ : Module.End ℂ _) t = 0 := by
  simpa using System.chern_pow_eq_zero (σ := Option σ) (η := t) (origin X σ)
    ⟨T.deg, (·.elim 0 T.val), Option.rec (zero_mem _) T.mem,
      T.irr_le.trans (Ideal.radical_mono (Ideal.span_mono (Set.range_subset_iff.2 fun s => ⟨some s, rfl⟩)))⟩ (by simp) (by simp)

theorem theta_single_chern (T : X.System (Option σ)) (t : C.Test ρ) : (Params.single T).theta (chern T.deg t) = 0 := by
  simpa [Params.theta_single, pow_succ] using chern_pow_system T t

namespace Cylinder

variable [IsDomain X.A] [hC : C.Smooth] (Q : Cylinder X σ) {A : X.G} {ξ : C.Test ρ}

theorem pull_chern (g : X.G) (t : C.Test ρ) : (C.hom Q.π).pull (chern g t) = chern (Q.π.deg g) ((C.hom Q.π).pull t) := Hom.pull_chern ..

theorem notMem_ideal {a : Q.V.A} (h : Q.slice.ring a ≠ 0) : a ∉ (Params.single Q.T).ideal :=
  mt (((Params.single Q.T).ideal_le (I := RingHom.ker Q.slice.ring)).2 (by simp) ·) h

theorem carries {y θ} (h : Carries (.empty X) A ξ y θ) (ne : y.val ≠ 0) :
    Carries (.single Q.T) (Q.π.deg A + Q.T.deg) ((C.hom Q.π).pull ξ) (Q.π.form y) ((C.hom Q.π).pull θ) := by
  obtain ⟨Y, _, D, hD, f, δ, div, ker, rfl, e⟩ := h
  have := div.toOnto
  obtain ⟨F, _, E, j, _, ker'⟩ := exists_cut (C.comap Q.π) (.span {(Q.π.form y).val})
  obtain ⟨p, -, hp, -⟩ := exists_factor f ((C.hom Q.π).comp j) (by simpa [ker] using ker'.ge (Ideal.mem_span_singleton_self _))
  have div' := isDivisor_of_ker ker' fun z => ne (by simpa using congrArg Q.slice.ring z)
  have e : chern (f.deg A) δ = f.pull ξ := by simpa [Params.theta, Params.forms] using e
  refine ⟨F, inferInstance, E, ⟨fun x z => ?_⟩, j, p.pull δ, div', ker', (div.baseChange (g := C.hom Q.π) div' (congrArg Hom.toMap hp) δ).symm, ?_⟩
  · have := (Map.Onto.smoothAt_iff f.toMap _).1 (hD.out _ (p.mem_Z.1 z))
    rw [← Map.pt_comp, show f.toMap.comp p.toMap = Q.π.comp j.toMap from congrArg Hom.toMap hp, Map.pt_comp] at this
    simpa [Map.Onto.smoothAt_iff j.toMap, ker, ker', Ideal.map_span] using Q.lifts this
  · rw [← Hom.pull_comp, ← hp, Hom.pull_comp, ← e, p.pull_chern, map_add, chern_add, LinearMap.add_apply, map_add,
      show p.deg (f.deg A) = j.deg (Q.π.deg A) from congr($(hp).deg A), add_eq_left]
    exact theta_single_chern (Q.T.pullback j.toMap) _

theorem probe {g : M} (h : Probe (.empty X) A ξ g) (free : X.Generated A) : Probe (.single Q.T) (Q.π.deg A + Q.T.deg) ((C.hom Q.π).pull ξ) g := by
  obtain ⟨Y, _, _, _, E, _, ι, _, imm, all, -, dim, ample, value⟩ := h
  have e : Q.π.comp (Q.slice.comp ι.toMap) = ι.toMap := congrArg (·.comp ι.toMap) Q.comp_slice
  refine ⟨Y, inferInstance, inferInstance, inferInstance, E, inferInstance, homOver (C.hom Q.π) ι _ e, inferInstanceAs (Q.slice.comp ι.toMap).Linear,
    (Map.Immersion.of_section Q.comp_slice).comp imm, all, by simp [homOver], by simpa [Q.dim] using dim, fun y => Q.ampleAt ?_ free, ?_⟩
  · rw [← Map.pt_comp]; convert ample y; exact e
  · rw [← Hom.pull_comp, ← value]; congr 2; exact hom_ext e

end Cylinder

theorem nonempty_datum [IsDomain X.A] [X.Integral] [hC : C.Smooth] {J : Type} [Fintype J] {y : J → X.Form} {A : X.G} {ξ w : C.Test ρ}
    {θ : J → C.Test ρ} {l : ℂ} {g : M} (ne : ∀ j, (y j).val ≠ 0) (free : X.Generated A) (rest : X.Generated (A - ∑ j, (y j).deg))
    (prim : chern A ξ = 0) (carries : ∀ j, Carries (.empty X) A ξ (y j) (θ j)) (sum : chern (A - ∑ j, (y j).deg) w + ∑ j, θ j = l • ξ)
    (probe : Probe (.empty X) A ξ g) : Nonempty (Datum C ρ l g) := by
  obtain ⟨n, S, deg, first⟩ : ∃ (n : ℕ) (S : X.System (Option (Fin n))), S.deg = A - ∑ j, (y j).deg ∧ S.val none ≠ 0 := by
    obtain ⟨n, s, mem, le⟩ := rest.exists_forms
    obtain ⟨a, m, ne⟩ := rest X.generic
    exact ⟨n, ⟨_, (·.elim a s), Option.rec m mem, le.trans (Ideal.radical_mono (Ideal.span_mono (Set.range_subset_iff.2 fun s => ⟨some s, rfl⟩)))⟩,
      rfl, fun (e : a = 0) => ne (by simp [e])⟩
  have kill : chern S.deg (chern A w - ξ) = 0 := by
    have (j : J) : chern A (θ j) = chern (y j).deg ξ := by
      obtain ⟨Y, _, D, _, f, δ, div, -, e, h⟩ := carries j
      have := div.toOnto
      have h : chern (f.deg A) δ = f.pull ξ := by simpa [Params.theta, Params.forms] using h
      rw [← e, ← f.gysin_chern, h, div.gysin_pull]
    rw [map_sub, chern_comm, deg, eq_sub_of_add_eq sum]
    simp [chern_sub, chern_sum, this, prim]
  obtain ⟨Q⟩ : Nonempty (Cylinder X (Fin n)) := inferInstance
  obtain ⟨u, du, vu⟩ : ∃ u : Q.V.Form, u.deg = Q.π.deg S.deg + Q.T.deg ∧ u.val = ∑ s, Q.π.ring (S.val s) * Q.T.val s :=
    ⟨⟨_, _, sum_mem (t := .univ) fun s _ => Q.V.mul_mem (Q.π.map_mem (S.mem s)) (Q.T.mem s) rfl⟩, rfl, rfl⟩
  have hu := Q.notMem_ideal (a := u.val) (by simpa [vu])
  refine ⟨{
    W := Q.V, C := C.comap Q.π, f := C.hom Q.π, B := .single Q.T, free := Q.free, J := Option J, y := (·.elim u fun j => Q.π.form (y j))
    notMem := Option.rec hu fun j => Q.notMem_ideal (by simpa using ne j), A := Q.π.deg A + Q.T.deg, sum_deg := by simp [du, deg]; abel
    generated := (free.comap _).add Q.generated, ξ := (C.hom Q.π).pull ξ
    primitive := by simp [chern_add, ← Q.pull_chern, prim, theta_single_chern]
    θ := (·.elim (chern u.deg ((C.hom Q.π).pull w)) fun j => (C.hom Q.π).pull (θ j)), carries := Option.rec ?_ fun j => Q.carries (carries j) (ne j)
    sum := by rw [← map_smul, ← map_smul, ← sum, ← deg]; simp [du, chern_add, Q.pull_chern, theta_single_chern]
    probe := Q.probe probe free }⟩
  obtain ⟨F, _, E, j, _, ker⟩ := exists_cut (C.comap Q.π) (.span {u.val})
  have div := isDivisor_of_ker ker fun z => hu (by simp [z])
  refine ⟨F, inferInstance, E, ⟨fun x z => ?_⟩, j, _, div, ker, div.gysin_pull _, ?_⟩
  · rw [Map.Onto.smoothAt_iff j.toMap, ker, vu]
    exact Q.lifts_universal S (hC.out _ ((C.hom Q.π).mem_Z.1 (j.mem_Z.1 z)))
  have := System.chern_pow_eq_zero ((S.pullback Q.π).pullback j.toMap) (Q.T.pullback j.toMap)
    (by simpa [vu] using ker.ge (Ideal.mem_span_singleton_self _)) (η := j.pull ((C.hom Q.π).pull (chern A w - ξ)))
    (by simp only [System.pullback_deg, ← j.pull_chern, ← Q.pull_chern, kill, map_zero])
  rw [Fintype.card_option, Nat.add_sub_cancel, ← Params.theta_single] at this
  simp only [map_sub, sub_eq_zero, Q.pull_chern, j.pull_chern] at this
  rw [map_add, chern_add, LinearMap.add_apply, map_add]
  exact (add_eq_left.2 (theta_single_chern (Q.T.pullback j.toMap) _)).trans this

end RamanujanBound.Sign
