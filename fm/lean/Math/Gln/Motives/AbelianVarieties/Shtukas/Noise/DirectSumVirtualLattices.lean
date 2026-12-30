import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory
open Filter Function Index

variable {R M M' M'' ι : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] [Fintype ι]

namespace Spaces.Boxes
variable {S : Spaces}

protected def congr (Y : S.Boxes R M) (e : M ≃ₗ[R] M') : S.Boxes R M' := fun n t => S.move (Res.congr n e).toEquiv (Y n t)

protected def prod (Y : S.Boxes R M) (Y' : S.Boxes R M') : S.Boxes R (M × M') :=
  fun n t => S.move (Res.prod R M M' n).symm.toEquiv (S.oplus (Y n t) (Y' n t))

def finPi : ∀ {k : ℕ}, (Fin k → S.Boxes R M) → S.Boxes R (Fin k → M)
  | 0, _ => fun _ _ => S.whole _ (-1)
  | _ + 1, Y => Boxes.congr (Boxes.prod (Y 0) (finPi fun j => Y j.succ)) (Fin.consLinearEquiv R fun _ => M)

protected def pi (Y : ι → S.Boxes R M) : S.Boxes R (ι → M) :=
  Boxes.congr (finPi fun j => Y ((Fintype.equivFin ι).symm j)) (.funCongrLeft R M (Fintype.equivFin ι))

end Spaces.Boxes

open Spaces

theorem Spaces.Boxes.pi_induction {I : Type} {S : I → Spaces} [Module.Free R M] [Module.Finite R M]
    (P : ∀ (M : Type) [AddCommGroup M] [Module R M], (∀ i, (S i).Boxes R M) → Prop)
    (zero : P (Fin 0 → M) fun i _ _ => (S i).whole _ (-1))
    (congr : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup M'] [Module R M']
      [Module.Free R M'] [Module.Finite R M'] (Y) (e : M ≃ₗ[R] M'), P M Y → P M' fun i => (Y i).congr e)
    (prod : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup M'] [Module R M']
      [Module.Free R M'] [Module.Finite R M'] (Y Y'), P M Y → P M' Y' → P (M × M') fun i => (Y i).prod (Y' i))
    {Y : ι → ∀ i, (S i).Boxes R M} (h : ∀ k, P M (Y k)) : P (ι → M) fun i => .pi fun k => Y k i := by
  suffices ∀ k (Y : Fin k → ∀ i, (S i).Boxes R M), (∀ j, P M (Y j)) → P (Fin k → M) fun i => .finPi fun j => Y j i from
    congr _ _ _ _ (this _ _ fun _ => h _)
  intro k
  induction k with
  | zero => exact fun _ _ => zero
  | succ k ih => exact fun Y h => congr _ _ _ _ (prod _ _ _ _ (h 0) (ih _ fun j => h j.succ))

namespace Fibre
variable [StateTheory] [ElementFunctorNoiseTheory] {I : Index} {S : I → System} {φ : Fibre I S}
  [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M'] [Module.Free R M''] [Module.Finite R M'']
  {Y Z : ∀ i, (S i).Boxes R M} {Y' Z' : ∀ i, (S i).Boxes R M'} {Y'' : ∀ i, (S i).Boxes R M''} {n t : I → ℕ} {τ a : ℝ}

section
variable {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Z : ∀ i, (S i).Flag (X i)}

theorem State.mem_move (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) {x : φ.E X'} :
    x ∈ φ.N (fun i => (S i).move (e i).toEquiv (Y i)) ↔ φ.hom (fun i => (e i).symm.toAddMonoidHom) x ∈ φ.N Y := by
  refine ⟨((h.move e).mor_iff h).1 (h.move_mor e) x, fun k => ?_⟩
  have := (h.mor_iff (h.move e)).1 (h.mor_move e) _ k
  rwa [hom_hom, hom_ext (f' := fun _ => .id _) (by simp), hom_id] at this

theorem State.same_iff (h : φ.State Y) (k : φ.State Z) : φ.Same Y Z ↔ φ.N Y = φ.N Z :=
  have := h.finite
  ⟨fun e => le_antisymm ((h.N_le_iff k).2 (h.self.congr (e.trans e.symm) e)) ((k.N_le_iff h).2 (h.self.congr e (e.trans e.symm))),
    fun e => ((h.N_le_iff k).1 e.le).same ((k.N_le_iff h).1 e.ge) h k⟩

theorem State.N_along [∀ i, Finite (X' i)] {j : ∀ i, X i →+ X' i} (h : φ.State Y) (hX : I.Sample X')
    (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.N (fun i => (S i).along (j i) (Y i)) = (φ.N Y).map (φ.hom j) := by
  have k := h.along hX hj
  obtain ⟨r, hr⟩ := I.skolem hj
  refine le_antisymm (fun x hx => ⟨φ.hom r x, ?_, ?_⟩) (AddSubgroup.map_le_iff_le_comap.2 ((h.mor_iff k).1 (h.mor_along hX hj)))
  · exact (k.mor_iff h).1 (h.along_mor hX hj h (h.self.of_eq (hr.mono fun _ e => (AddMonoidHom.ext e).symm))) x hx
  have z := k.smul le_rfl
  have := h.finite
  have := (k.mor_iff z).1 (h.along_mor (f := fun i => (j i).comp (r i) - .id _) hX hj z
    (Mor.zero.of_eq (hr.mono fun _ e => by ext; simp [e]))) x hx
  rwa [z.def_N.eq_bot (by rw [z.dim_N, k.rk_smul le_rfl, zero_mul]), hom_sub, hom_id, ← hom_hom, AddSubgroup.mem_bot,
    sub_eq_zero] at this

end

theorem isLattice_of_mem (l' : φ.IsLattice Y') (l'' : φ.IsLattice Y'') (f : I → M →ₗ[R] M') (g : I → M →ₗ[R] M'')
    (box : ∀ n t, I.Modulus n → t ≤ n → φ.Box (fun i => Y i (n i) (t i)) fun i => (Res.down R M (n i) (t i)).ker)
    (mem : ∀ n t, I.Modulus n → t ≤ n → ∀ x, x ∈ φ.N (fun i => Y i (n i) (t i)) ↔
      φ.hom (fun i => Res.map (n i) (f i)) x ∈ φ.N (fun i => Y' i (n i) (t i)) ∧
      φ.hom (fun i => Res.map (n i) (g i)) x ∈ φ.N fun i => Y'' i (n i) (t i)) :
    φ.IsLattice Y ∧ ∀ τ x, x ∈ φ.ball Y τ ↔ φ.act f x ∈ φ.ball Y' τ ∧ φ.act g x ∈ φ.ball Y'' τ := by
  refine ⟨⟨box, fun m a s n t t' hn le le' z => ?_, fun n n' t hn le le' => ?_⟩, fun τ x => ?_⟩
  · refine ((box n t hn le).mor_iff (box n t' hn le').toState).2 fun x hx => (mem n t' hn le' _).2 ?_
    have p := ((l'.state hn le).mor_iff (l'.state hn le')).1 (l'.smul m a s n t t' hn le le' z) _ ((mem n t hn le x).1 hx).1
    have q := ((l''.state hn le).mor_iff (l''.state hn le')).1 (l''.smul m a s n t t' hn le le' z) _ ((mem n t hn le x).1 hx).2
    simpa only [hom_hom, ← Res.map_comp, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
      using And.intro p q
  · have hn' := hn.mono le
    have l := le'.trans le
    refine ((box n t hn l).mor_iff (box n' t hn' le').toState).2 fun x hx => (mem n' t hn' le' _).2 ?_
    have p := ((l'.state hn l).mor_iff (l'.state hn' le')).1 (l'.down n n' t hn le le') _ ((mem n t hn l x).1 hx).1
    have q := ((l''.state hn l).mor_iff (l''.state hn' le')).1 (l''.down n n' t hn le le') _ ((mem n t hn l x).1 hx).2
    simpa only [hom_hom, Res.down_comp_map] using And.intro p q
  · simp only [mem_ball, ← forall_and, proj_act]
    exact forall₅_congr fun n t hn le _ => mem n t hn le _

namespace IsLattice

private theorem congr' (l : φ.IsLattice Y) (e : I → M ≃ₗ[R] M') :
    φ.IsLattice (fun i => (Y i).congr (e i)) ∧ ∀ τ x, x ∈ φ.ball (fun i => (Y i).congr (e i)) τ ↔
      φ.act (fun i => (e i).symm.toLinearMap) x ∈ φ.ball Y τ ∧ φ.act (fun i => (e i).symm.toLinearMap) x ∈ φ.ball Y τ := by
  refine isLattice_of_mem l l _ _ (fun n t hn le => ?_) fun n t hn le x =>
    ((l.state hn le).mem_move fun i => Res.congr (n i) (e i)).trans and_self_iff.symm
  refine (congrArg (φ.Box _) (funext fun i => AddSubgroup.ext (Res.mk_surjective.forall.2 fun x => ?_))).mp
    ((l.box n t hn le).move fun i => Res.congr (n i) (e i))
  simp [le i, mem_mults_equiv]

protected theorem congr (l : φ.IsLattice Y) (e : I → M ≃ₗ[R] M') : φ.IsLattice fun i => (Y i).congr (e i) := (l.congr' e).1

theorem mem_congr (l : φ.IsLattice Y) (e : I → M ≃ₗ[R] M') {x} :
    x ∈ φ.ball (fun i => (Y i).congr (e i)) τ ↔ φ.act (fun i => (e i).symm.toLinearMap) x ∈ φ.ball Y τ :=
  ((l.congr' e).2 τ x).trans and_self_iff

theorem bdd_congr (l : φ.IsLattice Y) (e : I → M ≃ₗ[R] M') :
    φ.Bdd Y (fun i => (Y i).congr (e i)) (fun i => (e i).toLinearMap) 0 :=
  (ElementFunctorNoiseTheory.bdd_iff l (l.congr e)).2 fun _ _ h => by simpa [l.mem_congr, act_act] using h

theorem bdd_congr_symm (l : φ.IsLattice Y) (e : I → M ≃ₗ[R] M') :
    φ.Bdd (fun i => (Y i).congr (e i)) Y (fun i => (e i).symm.toLinearMap) 0 :=
  (ElementFunctorNoiseTheory.bdd_iff (l.congr e) l).2 fun _ _ h => by simpa [l.mem_congr] using h

section
variable (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
include l l'

private theorem prod' : φ.IsLattice (fun i => (Y i).prod (Y' i)) ∧ ∀ τ x, x ∈ φ.ball (fun i => (Y i).prod (Y' i)) τ ↔
    φ.act (fun _ => .fst R M M') x ∈ φ.ball Y τ ∧ φ.act (fun _ => .snd R M M') x ∈ φ.ball Y' τ := by
  refine isLattice_of_mem l l' _ _ (fun n t hn le => ?_) fun n t hn le x =>
    (((l.state hn le).oplus (l'.state hn le)).mem_move fun i => (Res.prod R M M' (n i)).symm).trans ?_
  · refine (congrArg (φ.Box _) (funext fun i => AddSubgroup.ext (Res.mk_surjective.forall.2 fun x => ?_))).mp
      (((l.box n t hn le).oplus (l'.box n t hn le)).move fun i => (Res.prod R M M' (n i)).symm)
    simp [le i, mem_mults_prod, AddSubgroup.mem_prod]
  · rw [(l.state hn le).mem_oplus (l'.state hn le), hom_hom, hom_hom]; rfl

protected theorem prod : φ.IsLattice fun i => (Y i).prod (Y' i) := (l.prod' l').1

theorem mem_prod {x} : x ∈ φ.ball (fun i => (Y i).prod (Y' i)) τ ↔
    φ.act (fun _ => .fst R M M') x ∈ φ.ball Y τ ∧ φ.act (fun _ => .snd R M M') x ∈ φ.ball Y' τ := (l.prod' l').2 τ x

theorem bdd_prod_iff (l'' : φ.IsLattice Y'') {f : I → M'' →ₗ[R] M × M'} : φ.Bdd Y'' (fun i => (Y i).prod (Y' i)) f a ↔
    φ.Bdd Y'' Y (fun i => .fst R M M' ∘ₗ f i) a ∧ φ.Bdd Y'' Y' (fun i => .snd R M M' ∘ₗ f i) a := by
  simp only [ElementFunctorNoiseTheory.bdd_iff l'' (l.prod l'), ElementFunctorNoiseTheory.bdd_iff l'' l, ElementFunctorNoiseTheory.bdd_iff l'' l', l.mem_prod l', act_act,
    forall_and]

theorem bdd_fst : φ.Bdd (fun i => (Y i).prod (Y' i)) Y (fun _ => .fst R M M') 0 :=
  ((l.bdd_prod_iff l' (l.prod l')).1 (l.prod l').bdd_id).1

theorem bdd_snd : φ.Bdd (fun i => (Y i).prod (Y' i)) Y' (fun _ => .snd R M M') 0 :=
  ((l.bdd_prod_iff l' (l.prod l')).1 (l.prod l').bdd_id).2

theorem bdd_inl : φ.Bdd Y (fun i => (Y i).prod (Y' i)) (fun _ => .inl R M M') 0 := (l.bdd_prod_iff l' l).2 ⟨l.bdd_id, .zero⟩

theorem bdd_inr : φ.Bdd Y' (fun i => (Y i).prod (Y' i)) (fun _ => .inr R M M') 0 := (l.bdd_prod_iff l' l').2 ⟨.zero, l'.bdd_id⟩

theorem map_ball_eq {f : I → M →ₗ[R] M'} (h : φ.Bdd Y Y' f 0) (r : Module.finrank R M' ≤ Module.finrank R M)
    (inj : ∀ x ∈ φ.ball Y τ, φ.act f x = 0 → x = 0) : (φ.ball Y τ).map (φ.act f) = φ.ball Y' τ := by
  rcases le_total τ 0 with h0 | h0
  · simp [l.balls.nonpos h0, l'.balls.nonpos h0]
  refine ((l.inside τ).map l' h).eq_of_le_of_hdim_le (l'.inside τ)
    (AddSubgroup.map_le_iff_le_comap.2 fun _ hx => by simpa using h.mem l l' hx) ?_
  rw [(l.inside τ).hdim_map_eq_of_injOn l' h inj, l.balls.hdim h0, l'.balls.hdim h0]; gcongr

theorem bdd_inverse {f : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] M} {m : I → ℤ} (h : φ.Bdd Y Y' f 0)
    (r : Module.finrank R M' ≤ Module.finrank R M) (s : I.IntSize m a) (e : ∀ᶠ i in I.𝒰, ∀ x, g i (f i x) = m i • x) :
    φ.Bdd Y' Y g a := by
  have key (x) : φ.act g (φ.act f x) = m • x := by
    rw [act_act, smul_def, act_congr (f' := fun i => m i • .id) (e.mono fun _ h => LinearMap.ext h)]
  refine (ElementFunctorNoiseTheory.bdd_iff l' l).2 fun τ => ?_
  rw [← l.map_ball_eq l' h r fun x _ z => ElementFunctorNoiseTheory.eq_zero s (by rw [← key, z, map_zero])]
  rintro _ ⟨x, hx, rfl⟩
  exact key x ▸ l.smul_mem s.int_sizeLE hx

end

theorem ball_eq (l : φ.IsLattice Y) (l' : φ.IsLattice Z) (h : φ.Bdd Y Z (fun _ => .id) 0) : φ.ball Y τ = φ.ball Z τ := by
  rw [← l.map_ball_eq l' h le_rfl (by simp)]; ext; simp

theorem same (l : φ.IsLattice Y) (l' : φ.IsLattice Z) (h : φ.Bdd Y Z (fun _ => .id) 0) (hn : I.Modulus n) (le : t ≤ n) :
    φ.Same (fun i => Y i (n i) (t i)) fun i => Z i (n i) (t i) := by
  obtain ⟨τ, s⟩ := (hn.mono le).exists_powSize R
  rw [(l.state hn le).same_iff (l'.state hn le), ← l.balls.map_proj hn le s, ← l'.balls.map_proj hn le s, l.ball_eq l' h]

theorem of_subsingleton [Subsingleton M] : φ.IsLattice (R := R) (M := M) fun i _ _ => (S i).whole _ (-1) where
  box _ _ hn _ := (congrArg (φ.Box _) (Subsingleton.elim ..)).mp (box_whole (hn.sample_res R M))
  smul _ _ _ _ _ _ _ _ _ _ := whole_mor le_rfl _
  down _ _ _ _ _ _ := whole_mor le_rfl _

private theorem finPi {k : ℕ} {Y : Fin k → ∀ i, (S i).Boxes R M} (l : ∀ j, φ.IsLattice (Y j)) :
    φ.IsLattice (fun i => Boxes.finPi fun j => Y j i) ∧
      ∀ τ x, x ∈ φ.ball (fun i => Boxes.finPi fun j => Y j i) τ ↔ ∀ j, φ.act (fun _ => .proj j) x ∈ φ.ball (Y j) τ := by
  induction k with
  | zero =>
    refine ⟨of_subsingleton, fun τ x => iff_of_true ?_ finZeroElim⟩
    rw [← act_id x, act_ext (f' := fun _ => 0) fun _ _ => Subsingleton.elim .., act_zero]
    exact zero_mem _
  | succ k ih =>
    obtain ⟨l', e⟩ := ih fun j => l j.succ
    refine ⟨((l 0).prod l').congr _, fun τ x => (((l 0).prod l').mem_congr _).trans ?_⟩
    simp only [(l 0).mem_prod l', e, act_act, Fin.forall_fin_succ]
    rfl

section
variable {Y : ι → ∀ i, (S i).Boxes R M} (l : ∀ k, φ.IsLattice (Y k))
include l

protected theorem pi : φ.IsLattice fun i => Boxes.pi fun k => Y k i := (finPi fun _ => l _).1.congr _

theorem mem_pi {x} : x ∈ φ.ball (fun i => Boxes.pi fun k => Y k i) τ ↔ ∀ k, φ.act (fun _ => .proj k) x ∈ φ.ball (Y k) τ := by
  obtain ⟨l', e⟩ := finPi fun j => l ((Fintype.equivFin ι).symm j)
  refine (l'.mem_congr _).trans ((e _ _).trans ((Fintype.equivFin ι).forall_congr fun k => ?_).symm)
  rw [act_act, Equiv.symm_apply_apply]
  exact iff_of_eq (congrArg (· ∈ _) (act_ext (by simp) x))

theorem bdd_pi_iff (l' : φ.IsLattice Y') {f : I → M' →ₗ[R] ι → M} :
    φ.Bdd Y' (fun i => Boxes.pi fun k => Y k i) f a ↔ ∀ k, φ.Bdd Y' (Y k) (fun i => .proj k ∘ₗ f i) a := by
  simp only [ElementFunctorNoiseTheory.bdd_iff l' (.pi l), ElementFunctorNoiseTheory.bdd_iff l' (l _), mem_pi l, act_act]
  tauto

theorem bdd_proj (k : ι) : φ.Bdd (fun i => Boxes.pi fun k => Y k i) (Y k) (fun _ => .proj k) 0 :=
  (bdd_pi_iff l (.pi l)).1 (IsLattice.pi l).bdd_id k

theorem bdd_single [DecidableEq ι] (k : ι) :
    φ.Bdd (Y k) (fun i => Boxes.pi fun k => Y k i) (fun _ => .single R (fun _ => M) k) 0 :=
  (bdd_pi_iff l (l k)).2 fun j => by
    obtain rfl | ne := eq_or_ne j k
    exacts [(l j).bdd_id.cast (by simp) le_rfl, Bdd.zero.cast (by simp [ne]) le_rfl]

end
end IsLattice
end Fibre
end ShtukaTheory
