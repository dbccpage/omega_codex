import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Universal
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Clifford
import Gln.GaussianModel.Ramanujan.Cycles.ChernClass

noncomputable section
namespace RamanujanBound.Variety
open Test Finset Hyper
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ Γ M} {σ : Type} [Fintype σ] {C : X.Covering Γ} {c : X.Point → M} {V : X.Mod}

theorem Covering.of_sub_eq (o : V.IsCoherentSupportedIn (C.dom ρ c)) {g : X.G} {f} (hf : f ∈ V.homDeg V g) (P Q : Submodule X.A V) [V.Homog P] [V.Homog Q]
    [V.Homog f.ker] (into : ∀ v ∈ P, f v ∈ Q) (onto : ∀ x : X.Point, ∀ v ∈ Q, ∃ r ∉ x.ideal, ∃ u ∈ P, f u = r • v) :
    C.of ρ c (V.sub P) = C.of ρ c (V.sub (P ⊓ f.ker)) + twist g (C.of ρ c (V.sub Q)) := by
  rw [twist_of (o.sub Q)]
  refine (isRule_of.additive c).of_exactOn (U := V.sub (P ⊓ f.ker)) (W := (V.sub Q).twist g) (o.sub P) ⟨Submodule.inclusion inf_le_left, id⟩
    ⟨f.restrict into, hf _ _⟩ (.of_injective (Submodule.inclusion_injective inf_le_left)) (.of_exact fun v => ?_) (surjOn_iff.2 fun x _ v => ?_)
  · simp [Subtype.ext_iff]
  · obtain ⟨r, n, u, m, e⟩ := onto x v v.2
    exact ⟨r, n, ⟨u, m⟩, Subtype.ext e⟩

private def kappa (n : ℕ) (g : X.G) : ℕ → Module.End ℂ (C.Test ρ)
  | 0 => 1
  | j + 1 => n.choose (j + 1) • (1 : Module.End ℂ _) - twist g * kappa n g j

variable (V σ) in
@[instance_reducible] private def exterior : X.Mod := Mod.pi fun _ : Finset σ => V

omit [X.Projective] in
private theorem homog_ker {g : X.G} {f} (hf : f ∈ V.homDeg V g) : V.Homog f.ker :=
  (fun u : V ⟶ V.twist g => (inferInstance : V.Homog u.hom.ker)) ⟨f, hf _ _⟩

private theorem flag_of (S T : X.System σ) (e : ∑ i, S.val i * T.val i = 0) (o : V.IsCoherentSupportedIn (C.dom ρ c)) :
    ∑ j ∈ range (Fintype.card σ + 1), ((-twist T.deg) ^ j : Module.End ℂ _) (kappa (Fintype.card σ) S.deg j (C.of ρ c V)) = 0 := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  let W := exterior σ V
  have o' : W.IsCoherentSupportedIn (C.dom ρ c) := .pi fun _ => o
  have add := (Covering.isRule_of (C := C) (ρ := ρ)).additive c
  have hd : contract S.val ∈ W.homDeg W S.deg := fun g v h => by
    rw [contract, LinearMap.sum_apply]
    refine sum_mem fun i _ => W.smul_mem' (S.mem i) (h := g) fun U _ => ?_
    exact ite_mem.2 ⟨fun _ => zero_mem (V.deg g), fun _ => zsmul_mem (K := V.deg g) (h _ trivial) _⟩
  have he : wedge T.val ∈ W.homDeg W T.deg := fun g v h => by
    rw [wedge, LinearMap.sum_apply]
    refine sum_mem fun i _ => W.smul_mem' (T.mem i) (h := g) fun U _ => ?_
    exact ite_mem.2 ⟨fun _ => zsmul_mem (K := V.deg g) (h _ trivial) _, fun _ => zero_mem (V.deg g)⟩
  have := homog_ker hd
  have := homog_ker he
  have hL j : W.Homog (power X.A σ V j) := W.homog_of_proj fun g v h U n =>
    (Mod.proj_hom (W.ofHom V (.proj U) fun _ _ m => m U trivial) g v).symm.trans ((congrArg _ (h U n)).trans (map_zero _))
  let K j : Submodule X.A W := power X.A σ V j ⊓ (contract S.val).ker
  let Z j : Submodule X.A W := K j ⊓ (wedge T.val).ker
  have free j : C.of ρ c (W.sub (power X.A σ V j)) = (Fintype.card σ).choose j • C.of ρ c V := by
    rw [← Fintype.card_finset_len, ← card_univ, ← sum_const, ← add.pi fun _ => o]
    refine add.of_bijective (o'.sub _) ⟨.pi fun U => LinearMap.proj (φ := fun _ => V) U.1 ∘ₗ (power X.A σ V j).subtype, fun h U _ => h U.1 trivial⟩ ⟨fun u v h => ?_, fun v =>
      ⟨⟨fun U => if h : #U = j then v ⟨U, h⟩ else 0, fun U n => by simp [n]⟩, funext fun U => dite_eq_left U.2⟩⟩
    refine Subtype.ext (funext fun U => ?_)
    by_cases n : #U = j
    exacts [congrFun h ⟨U, n⟩, (u.2 U n).trans (v.2 U n).symm]
  have first j : kappa (Fintype.card σ) S.deg j (C.of ρ c V) = C.of ρ c (W.sub (K j)) := by
    induction j with
    | zero => simp [kappa, show K 0 = power X.A σ V 0 from inf_eq_left.2 fun _ => contract_eq_zero _, free]
    | succ j ih =>
      refine sub_eq_of_eq_add ((free _).symm.trans ?_)
      rw [Module.End.mul_apply, ih]
      refine Covering.of_sub_eq o' hd _ (K j) (fun v h => ⟨contract_mem _ h, contract_contract ..⟩) fun x v h => ?_
      obtain ⟨i, n⟩ := S.exists_val_notMem x
      exact ⟨_, n, _, up_mem i h.1, by rw [contract_up, h.2, map_zero, sub_zero]⟩
  have second j : C.of ρ c (W.sub (K j)) = C.of ρ c (W.sub (Z j)) + twist T.deg (C.of ρ c (W.sub (Z (j + 1)))) := by
    refine Covering.of_sub_eq o' he _ _ (fun v h => ⟨⟨wedge_mem _ h.1, ?_⟩, wedge_wedge ..⟩) fun x v h => ?_
    · exact (contract_wedge (M := V) v _ _).trans (by rw [e, zero_smul, h.2, map_zero, sub_zero])
    obtain ⟨i, n⟩ := T.exists_val_notMem x
    exact ⟨_, n, _, ⟨down_mem i h.1.1, (contract_down (M := V) i v _).trans (by rw [h.1.2, map_zero, neg_zero])⟩,
      by rw [wedge_down, h.2, map_zero, sub_zero]⟩
  have bot : C.of ρ c (W.sub (Z 0)) = 0 := add.null fun ⟨v, h⟩ => mem_torsion_iff_forms.2 fun x => by
    obtain ⟨i, n⟩ := T.exists_val_notMem x
    exact ⟨T.form i, n, by simpa [down_eq_zero i h.1.1, LinearMap.mem_ker.1 h.2] using (wedge_down i v T.val).symm⟩
  have top : C.of ρ c (W.sub (Z (Fintype.card σ + 1))) = 0 := add.null fun v => by
    rw [show v = 0 from Subtype.ext (funext fun U => v.2.1.1 U (by have := U.card_le_univ; omega))]
    exact zero_mem _
  simpa only [bot, top, first, second, pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg, map_add, map_zero, sub_neg_eq_add, sub_zero]
    using sum_range_sub' (fun j => ((-twist T.deg) ^ j : Module.End ℂ _) (C.of ρ c (W.sub (Z j)))) (Fintype.card σ + 1)

theorem System.chern_pow_eq_zero (S T : X.System σ) (e : ∑ i, S.val i * T.val i = 0) {η : C.Test ρ}
    (h : chern S.deg η = 0) : (chern T.deg ^ (Fintype.card σ - 1) : Module.End ℂ _) η = 0 := by
  have rel (t : C.Test ρ) : ∑ j ∈ range (Fintype.card σ + 1), ((-twist T.deg) ^ j : Module.End ℂ _) (kappa (Fintype.card σ) S.deg j t) = 0 := by
    induction t using Test.induction with
    | zero => simp
    | add s t a b => simp [sum_add_distrib, a, b]
    | of c _ V _ _ o => exact flag_of S T e o
  generalize Fintype.card σ = n at rel
  obtain _ | n := n
  · simpa [kappa] using rel η
  have value j : kappa (n + 1) S.deg j η = n.choose j • η := by
    induction j with
    | zero => simp [kappa]
    | succ j ih => simp [kappa, ih, chern_eq_zero_iff.1 h, Nat.choose_succ_succ]
  have z : ((-twist T.deg + 1) ^ n : Module.End ℂ _) η = 0 := by
    simpa [(Commute.one_right (-twist T.deg : Module.End ℂ (C.Test ρ))).add_pow, sum_range_succ _ (n + 1), value] using rel η
  have comm : Commute (-todd (-T.deg)) (-twist T.deg + 1 : Module.End ℂ (C.Test ρ)) := .neg_left <| .add_right (.neg_right <| .symm <|
    LinearMap.ext <| map_todd _ fun t => by simp only [← Module.End.mul_apply, ← twist_add, add_comm]) (.one_right _)
  rw [show chern T.deg = -todd (-T.deg) * (-twist T.deg + 1 : Module.End ℂ (C.Test ρ)) by
    rw [← neg_neg (chern T.deg), ← chern_neg, chern, neg_neg, neg_add_eq_sub]; rfl, Nat.add_sub_cancel, comm.mul_pow, Module.End.mul_apply, z, map_zero]

theorem System.chern_pow_hyper (S : X.System σ) {C : S.hyper.Covering Γ} {η : C.Test ρ} (h : chern (S.hyperMap.deg S.deg) η = 0) :
    (chern S.dual.deg ^ (Fintype.card σ - 1) : Module.End ℂ _) η = 0 :=
  (S.pullback S.hyperMap).chern_pow_eq_zero S.dual S.sum_dual h

end RamanujanBound.Variety
