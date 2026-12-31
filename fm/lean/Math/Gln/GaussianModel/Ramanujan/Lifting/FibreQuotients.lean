import Gln.GaussianModel.Ramanujan.Lifting.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Koszul.GradedComplex
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety Finset Function

variable {k : Type} [CommRing k] {P : Variety k} [P.Projective] {M N : P.Mod}

variable {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → P.Form} {h₀ : P.G}

theorem good_deep_modIdeal (ex : ∀ (x : P.Point) {c : Finset σ → M}, Koszul.d (fun i => (s i).val) c = 0 → c univ = 0 →
      ∃ a ∉ x.ideal, ∃ b, Koszul.d (fun i => (s i).val) b = a • c) {q : M ⟶ N} (onto : Surjective q.hom)
    (ker : ∀ m, q m = 0 ↔ m ∈ Ideal.span (.range fun i => (s i).val) • (⊤ : Submodule P.A M)) (g : P.G) :
    ((∀ T : Finset σ, M.Good (g + ∑ i ∈ T, (s i).deg)) → N.Good (g + ∑ i, (s i).deg) ∧ ∀ p ≠ Fintype.card σ, M.KoszulExact s p g) ∧
      ∀ D h, (∀ T : Finset σ, M.Deep (D + Fintype.card σ) h (g + ∑ i ∈ T, (s i).deg)) → N.Deep D h (g + ∑ i, (s i).deg) := by
  have torsion {p} (l : p < Fintype.card σ) {Q : P.Mod} {π : M.koszul s p ⟶ Q} (ker : ∀ c, π c = 0 ↔ ∃ b, Koszul.d (fun i => (s i).val) b = M.pad s p c)
      {c} (z : M.koszulD s p c = 0) : π c ∈ P.torsion Q := mem_torsion_iff_forms.2 fun x =>
    (Mod.exists_form_of_deg _ (S := π.hom.ker) (T := (M.koszulD s p).hom.ker) (fun _ c _ z => (ex x (Mod.koszulD_eq_zero.1 z)
      (Mod.pad_of_ne c l.ne')).imp fun a => .imp_right fun e => (ker _).2 (by rwa [map_smul])) z).imp fun _ => .imp_right (map_smul ..).symm.trans
  have key (p) (l : p ≤ Fintype.card σ) : ∃ (Q : P.Mod) (π : M.koszul s p ⟶ Q), Surjective π.hom ∧
      (∀ c, π c = 0 ↔ ∃ b, Koszul.d (fun i => (s i).val) b = M.pad s p c) ∧ ((∀ T : Finset σ, M.Good (g + ∑ i ∈ T, (s i).deg)) → Q.Good g) ∧
      ∀ D h, (∀ T : Finset σ, M.Deep (D + p) h (g + ∑ i ∈ T, (s i).deg)) → Q.Deep D h g := by
    have good (p) (h : ∀ T : Finset σ, M.Good (g + ∑ i ∈ T, (s i).deg)) : (M.koszul s p).Good g := Mod.good_pi.2 fun _ => Mod.good_twist.2 (h _)
    have deep (p D h) (d : ∀ T : Finset σ, M.Deep D h (g + ∑ i ∈ T, (s i).deg)) : (M.koszul s p).Deep D h g :=
      Mod.deep_pi fun _ => Mod.deep_twist.2 (d _)
    induction p with
    | zero =>
      exact ⟨_, 𝟙 _, surjective_id, fun c => ⟨fun (h : c = 0) => ⟨0, by simp [h]⟩, fun ⟨b, e⟩ =>
        (one_smul P.A c).symm.trans (Mod.smul_eq_zero_of_d (e.trans (one_smul ..).symm))⟩, good 0, deep 0⟩
    | succ p ih =>
      obtain ⟨Q, π, onto, ker, hg, hd⟩ := ih (by omega)
      obtain ⟨u, hu⟩ := Mod.exists_desc (M.koszulD s p) onto fun c h => ((ker c).1 h).elim fun b e => Mod.koszulD_eq_zero.2 (e ▸ Koszul.d_d ..)
      replace hu (c) : u (π c) = M.koszulD s p c := congr($hu c)
      let v : _ ⟶ Mod.coker (M.koszulD s p) := Mod.toQuot ..
      have hv (c) : v c = 0 ↔ ∃ b, M.koszulD s p b = c := Submodule.Quotient.mk_eq_zero _
      have x : Function.Exact u.hom v.hom := fun c => (hv c).trans (by simp only [Set.mem_range, onto.exists, hu])
      have sv : Surjective v.hom := Submodule.mkQ_surjective _
      have E : P.ShortExact u.hom v.hom := .of_on ((Mod.injOn_iff u).2 fun x _ => onto.forall.2 fun c z =>
        mem_torsion_iff_forms.1 (torsion l ker (hu c ▸ z)) x) (.of_exact x) (.of_surjective sv)
      refine ⟨_, v, sv, fun c => (hv c).trans ⟨fun ⟨b, e⟩ => ⟨_, e ▸ (Mod.pad_koszulD b).symm⟩, fun ⟨b, e⟩ =>
        one_smul P.A c ▸ Mod.exists_koszulD (e.trans (one_smul ..).symm)⟩, fun h => ?_, fun D h d =>
        Mod.deep₃ E (hd _ h fun T => (d T).of_le (by omega)) (deep _ _ _ fun T => (d T).of_le (by omega))⟩
      have null : P.Null (Mod.ker u) := fun m a i => (E.inj m.1 m.2 a i).imp fun _ e => Subtype.ext e
      have : (Mod.image u).Good g := Mod.good₃ (f := Q.incl u.hom.ker) (g := Mod.toImage u) Subtype.val_injective
        (fun m => Subtype.ext_iff.trans ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨n, e⟩ => e ▸ n.2⟩) (Mod.toImage_surjective u)
        ((Mod.good_of_null null).2 (eq_bot_iff.2 fun m hm => Subtype.ext ((hg h).eq_zero hm (E.inj m.1 m.2)))) (hg h)
      exact Mod.good₃ (f := Mod.incl _ u.hom.range) Subtype.val_injective (fun c => (x c).trans ⟨fun h => ⟨⟨c, h⟩, rfl⟩, fun ⟨n, e⟩ => e ▸ n.2⟩)
        sv this (good _ h)
  obtain ⟨Q, π, sπ, kπ, hg, hd⟩ := key _ le_rfl
  let f : M.koszul s (Fintype.card σ) ⟶ N.twist (∑ i, (s i).deg) := Mod.piProj _ ⟨univ, rfl⟩ ≫ Mod.twistMap q _
  have kf (c) : f c = 0 ↔ π c = 0 := (ker _).trans ((Submodule.Quotient.mk_eq_zero _).symm.trans ((Mod.exact_fromKoszul c).trans (kπ c).symm))
  obtain ⟨u, hu⟩ := Mod.exists_desc f sπ fun c => (kf c).2
  replace hu (c) : u (π c) = f c := congr($hu c)
  have b : Bijective u.hom := ⟨(injective_iff_map_eq_zero _).2 (sπ.forall.2 fun c => hu c ▸ (kf c).1), onto.forall.2 fun m => ⟨_, hu fun _ => m⟩⟩
  refine ⟨fun h => ⟨Mod.good_twist.1 ((Mod.good_congr u b).1 (hg h)), fun p ne => ?_⟩, fun D h d =>
    Mod.deep_twist.1 ((Mod.deep_congr u (.of_bijective b)).1 (hd D h d))⟩
  refine ne.lt_or_gt.elim (fun l c hc z => ?_) fun l => .of_eq_bot fun T e => absurd (card_le_univ T) (by omega)
  obtain ⟨Q, π, -, ker, good, -⟩ := key p l.le
  obtain ⟨c, d, rfl⟩ := hc.exists_pad
  exact (ker c).1 ((good h).eq_zero (π.map_mem d) (torsion l ker (Mod.koszulD_eq_zero.2 z)))

theorem eventually_injective (J : Ideal P.A) [P.Homog J] {H : P.Mod → Prop} (good : ∀ᶠ g in far h₀, ∀ M, H M → M.Good g)
    (flat : ∀ M, H M → P.FlatOn (P.zeros J) M) : ∀ᶠ g in far h₀, ∀ M, H M → ∀ t ∈ ((P.O.sub J).tensor M).deg g, J.subtype.rTensor M t = 0 → t = 0 := by
  obtain ⟨B, hB⟩ := Mod.exists_good_tensor (P.O.sub J)
  have off : P.FlatOn (P.zeros J)ᶜ (P.A ⧸ J) := flatOn_of_disjoint (Set.disjoint_left.2 fun x n => notMem_supp_quot.2 fun m =>
    (SetLike.not_le_iff_exists.1 (show ¬ J ≤ x.ideal from n)).imp fun a h => ⟨h.2, J.mul_mem_right _ h.1⟩)
  have i : P.InjOn (P.zeros J)ᶜ J.subtype := .of_injective Subtype.val_injective
  have e : P.ExactOn (P.zeros J)ᶜ J.subtype J.mkQ := .of_exact (LinearMap.exact_subtype_mkQ J)
  have s : P.SurjOn (P.zeros J)ᶜ J.mkQ := .of_surjective J.mkQ_surjective
  filter_upwards [B.eventually_all.2 fun b _ => far_add good b] with g h M m t d z
  have inj : P.InjOn .univ (J.subtype.rTensor M) := fun x _ =>
    (em _).elim ((flat M m).injOn_rTensor (.of_injective Subtype.val_injective) x) (off.injOn_rTensor_of_coker i e s x)
  refine ((Mod.good_congr _ ((Mod.isIso_iff (Mod.tensorComm M (P.O.sub J)).hom).1 inferInstance)).1 (hB M (fun x =>
    (em _).imp (flat M m x) (FlatOn.kernel flatOn_of_flat off i e s x)) g fun b l => h b l M m)).eq_zero d ?_
  exact (ShortExact.of_on (f := Mod.tensorMap (P.O.incl J) (𝟙 M)) (g := Mod.toQuot _ (Mod.tensorMap (P.O.incl J) (𝟙 M)).hom.range) inj
    (.of_exact (LinearMap.exact_map_mkQ_range _)) (.of_surjective (Submodule.mkQ_surjective _))).inj t z

end RamanujanBound.Lift
