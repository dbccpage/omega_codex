import Gln.GaussianModel.Varieties.Jets.TaylorOperators
import Gln.GaussianModel.Varieties.Jets.HighSyzygies

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function CategoryTheory TensorProduct

variable {k : Type} [CommRing k] {X Y : Variety k} {S T : Blocks} {E F H : Y.Mod}

@[elab_as_elim] theorem pull_induction {d : X.G × Y.G} {C : (X.snd Y).pull E → Prop} {ξ} (h : ξ ∈ ((X.snd Y).pull E).deg d)
    (of : ∀ a ∈ X.deg d.1, ∀ m ∈ E.deg d.2, C ((X.fst Y).ring a • (X.snd Y).toPull E m)) (add : ∀ ξ η, C ξ → C η → C (ξ + η)) : C ξ :=
  (X.snd Y).pull_induction h (fun g l z hz m hm q => box_deg_induction hz (fun a ha b hb => by
    subst q
    rw [mul_comm, mul_smul, ← LinearMap.map_smulₛₗ]
    exact of a (X.O.mem_of_eq ha (add_zero _).symm) _ (E.smul_mem hb hm)) fun _ _ a b => by rw [add_smul]; exact add _ _ a b) add

theorem pull_onto (π : F ⟶ H) {d : X.G × Y.G} (h : ∀ m ∈ H.deg d.2, ∃ f, π f = m) {ξ} (m : ξ ∈ ((X.snd Y).pull H).deg d) : ∃ f, (X.snd Y).pullMap π f = ξ :=
  pull_induction (C := (· ∈ ((X.snd Y).pullMap π).hom.range)) m
    (fun _ _ m hm => have ⟨f, q⟩ := h m hm; Submodule.smul_mem _ _ ⟨(X.snd Y).toPull F f, q ▸ rfl⟩) fun _ _ => add_mem

theorem shortExact_map {Z : Variety k} (Φ : Y.Mod ⥤ Z.Mod) [Φ.Additive] (h : ∀ {E F H : Y.Mod} (i : E ⟶ F) (π : F ⟶ H), (∀ m, π (i m) = 0) →
    Y.ExactOn .univ i.hom π.hom → Z.ExactOn .univ (Φ.map i).hom (Φ.map π).hom) (i : E ⟶ F) (π : F ⟶ H) (z : ∀ m, π (i m) = 0) (s : Y.ShortExact i.hom π.hom) :
    Z.ShortExact (Φ.map i).hom (Φ.map π).hom := by
  refine .of_on ?_ (h i π z (s.exactOn _)) ?_
  · have := h (0 : E ⟶ E) i (by simp) (by simpa [exactOn_iff, injOn_iff, eq_comm (a := (0 : E))] using s.injOn .univ)
    simpa [exactOn_iff, injOn_iff, eq_comm (a := (0 : Φ.obj E))] using this
  · have := h π (0 : H ⟶ H) (by simp) (by simpa [exactOn_iff, surjOn_iff] using s.surjOn .univ)
    simpa [exactOn_iff, surjOn_iff] using this

variable (p : Map Y X) [p.Linear] (I : Ideal (X.prod X).A) [(X.prod X).Homog I]

abbrev thicken : Y.Mod ⥤ (X.prod Y).Mod where
  obj E := ((X.snd Y).pull E).modIdeal (I.map (cross p).ring)
  map f := Mod.modIdealMap ((X.snd Y).pullMap f) _
  map_id E := Mod.hom_ext ((Submodule.mkQ_surjective _).forall.2 fun m => congr(Submodule.mkQ _ ($((X.snd Y).pullFunctor.map_id E).hom m)))
  map_comp f g := Mod.hom_ext ((Submodule.mkQ_surjective _).forall.2 fun m => congr(Submodule.mkQ _ ($((X.snd Y).pullFunctor.map_comp f g).hom m)))

instance : (thicken p I).Additive := ⟨fun {_ _ f g} =>
  Mod.hom_ext ((Submodule.mkQ_surjective _).forall.2 fun m => congr(Submodule.mkQ _ ($((X.snd Y).pullFunctor.map_add (f := f) (g := g)).hom m)))⟩

variable (E) in
def toThickening₂ : E →ₛₗ[(X.snd Y).ring] (thicken p I).obj E := (Submodule.mkQ _).comp ((X.snd Y).toPull E)

variable {p I}

theorem thicken_toThickening₂ (f : E ⟶ F) (m) : (thicken p I).map f (toThickening₂ E p I m) = toThickening₂ F p I (f m) := rfl

@[elab_as_elim] theorem thicken_induction {d : X.G × Y.G} {C : (thicken p I).obj E → Prop} {ξ} (h : ξ ∈ ((thicken p I).obj E).deg d)
    (of : ∀ a ∈ X.deg d.1, ∀ m ∈ E.deg d.2, C ((X.fst Y).ring a • toThickening₂ E p I m)) (add : ∀ ξ η, C ξ → C η → C (ξ + η)) : C ξ :=
  have ⟨_, h, q⟩ := h; q ▸ pull_induction (C := fun ξ => C (Submodule.mkQ _ ξ)) h of fun _ _ => add _ _

variable (p E) in
theorem FirstVariableOperator.Kills.exists_eval {D : FirstVariableOperator X} (h : D.Kills I) : ∃ Λ : (thicken p I).obj E →+ E, (∀ z m, Λ (z • toThickening₂ E p I m) = D.along p z • m) ∧
    ∀ b ξ, Λ ((X.snd Y).ring b • ξ) = b • Λ ξ := by
  obtain ⟨Λ, q⟩ : ∃ Λ : (X.snd Y).Pull E →+ E, ∀ z m, Λ (z • (X.snd Y).toPull E m) = D.along p z • m := by
    let := (X.snd Y).ring.toAlgebra
    let Λ : (X.prod Y).A ⊗[Y.A] E →+ E := liftAddHom ((smulAddHom Y.A E).comp (D.along p)) fun b z m =>
      (congrArg (· • m) ((D.along_mul p b z).trans (mul_comm ..))).trans (mul_smul ..)
    exact ⟨Λ, fun z m => congrArg Λ (tmul_eq_smul_one_tmul z m).symm⟩
  have zero (ξ) : ∀ z ∈ I.map (cross p).ring, Λ (z • ξ) = 0 := Map.Pull.induction _ (fun m z k => by rw [q, h.along p k, zero_smul])
    (fun _ _ a b z k => by rw [smul_add, map_add, a z k, b z k, add_zero]) (fun b _ a z k => by rw [smul_smul, a _ (Ideal.mul_mem_right b _ k)]) ξ
  have lin (b ξ) : ∀ z : (X.prod Y).A, Λ ((X.snd Y).ring b • z • ξ) = b • Λ (z • ξ) := Map.Pull.induction _ (fun m z => by rw [smul_smul, q, q, D.along_mul p, mul_smul])
    (fun _ _ a b z => by simp only [smul_add, map_add, a, b]) (fun b _ a z => by rw [smul_smul z, a]) ξ
  exact ⟨QuotientAddGroup.lift _ Λ fun _ m => Submodule.smul_induction_on m (fun z k ξ _ => zero ξ z k) fun _ _ => Λ.ker.add_mem, q,
    fun b => (Submodule.mkQ_surjective _).forall.2 fun ξ => by simpa only [one_smul] using! lin b ξ 1⟩

namespace Frame
variable {g h : X.G} {w : X.A} (f : Frame X I g h w) {d : X.G × Y.G} {ξ : (thicken p I).obj E}

variable (p E) in
def eval (r : f.ι) : (thicken p I).obj E →+ E := ((f.kills r).exists_eval E p).choose

theorem eval_apply (r z m) : f.eval E p r (z • toThickening₂ E p I m) = (f.D r).along p z • m := ((f.kills r).exists_eval E p).choose_spec.1 z m

theorem eval_smul (r b ξ) : f.eval E p r ((X.snd Y).ring b • ξ) = b • f.eval E p r ξ := ((f.kills r).exists_eval E p).choose_spec.2 b ξ

theorem eval_fst (r a m) : f.eval E p r ((X.fst Y).ring a • toThickening₂ E p I m) = p.ring ((f.D r).hom ((X.fst X).ring a)) • m := by
  rw [eval_apply, ← one_mul (p.ring _), ← FirstVariableOperator.along_cross, map_one, one_mul, pair_fst]

theorem eval_mem (m : ξ ∈ ((thicken p I).obj E).deg d) (r) : f.eval E p r ξ ∈ E.deg (p.deg h + d.2) :=
  thicken_induction m (fun a _ _ m => by rw [eval_fst]; exact E.smul_mem (p.map_mem (f.D_mem r a)) m) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem eval_map (m : ξ ∈ ((thicken p I).obj E).deg d) (u : E ⟶ F) (r) : f.eval F p r ((thicken p I).map u ξ) = u (f.eval E p r ξ) :=
  thicken_induction m (fun _ _ _ _ => by rw [LinearMap.map_smul, thicken_toThickening₂, eval_fst, eval_fst, LinearMap.map_smul]) fun _ _ a b => by simp only [map_add, a, b]

theorem expand {l} (m : ξ ∈ ((thicken p I).obj E).deg (g, l)) :
    ∑ r, (cross p).ring (f.v r) • toThickening₂ E p I (f.eval E p r ξ) = (X.snd Y).ring (p.ring w) • ξ := by
  refine thicken_induction m (fun a h m _ => ?_) fun _ _ a b => by simp only [map_add, smul_add, sum_add_distrib, a, b]
  rw [sum_congr rfl fun r _ => by rw [eval_fst, LinearMap.map_smulₛₗ, smul_smul], ← sum_smul, smul_smul, eq_comm, ← sub_eq_zero, ← sub_smul]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ?_ trivial)
  simpa only [map_sub, map_sum, map_mul, cross_snd, pair_fst, mul_comm ((cross p).ring (f.v _))] using Ideal.mem_map_of_mem (cross p).ring (f.sum a h)

end Frame

variable [e : Embedded X S] [base : Base X] {t : S.ι → ℕ}

variable (p t) in
theorem exists_local_frame (z : (X.prod Y).Point) (d : X.G) : ∃ (g h : X.G) (w : X.A) (_ : Frame X (e.thick t) g h w), ∃ s ∈ X.deg (g - d),
    (X.snd Y).ring (p.ring w) * (X.fst Y).ring s ∉ z.ideal := by
  obtain ⟨a, c, frame⟩ := exists_frame X
  obtain ⟨v, s, n, q⟩ := e.exists_notMem ((X.fst Y).pt z) d (e.unit (a + t))
  have := mt e.irr_le_iff.2 ((p.comp (X.snd Y)).irr_not_le z)
  push Not at this
  choose j hj using this
  obtain ⟨f⟩ := frame t (a + t + v) _ le_self_add le_rfl j
  exact ⟨_, _, _, f, _, X.O.mem_of_eq s.mem (by rw [e.unit_plus, ← q]; abel), z.isPrime.mul_notMem
    ((z.ideal.comap (p.comp (X.snd Y)).ring).primeCompl.pow_mem (prod_pow_notMem hj _) 2) (mt ((X.fst Y).mem_pt s.mem).2 n)⟩

theorem exactOn_thicken (i : E ⟶ F) (π : F ⟶ H) (zero : ∀ m, π (i m) = 0) (ex : Y.ExactOn .univ i.hom π.hom) :
    (X.prod Y).ExactOn .univ ((thicken p (e.thick t)).map i).hom ((thicken p (e.thick t)).map π).hom := by
  refine Mod.exactOn_of_deg _ _ (fun m => congr($(show (thicken p (e.thick t)).map i ≫ (thicken p _).map π = 0 by
    rw [← Functor.map_comp, Mod.hom_ext (f := i ≫ π) (g := 0) zero, Functor.map_zero]).hom m)) fun z _ d ξ m null => ?_
  obtain ⟨g, h, w, f, s, hs, n⟩ := exists_local_frame p t z d.1
  replace m := Mod.smul_mem' _ ((X.fst Y).map_mem hs) m (l := (g, d.2)) (Prod.ext (sub_add_cancel ..) (zero_add _))
  choose b hb v q using fun r => (Mod.exactOn_iff i π zero).1 ex ((X.snd Y).pt z) trivial _
    ((f.eval_map m π r).symm.trans (by rw [LinearMap.map_smul, null, smul_zero, map_zero]))
  refine ⟨_, z.isPrime.mul_notMem (z.ideal.primeCompl.prod_mem (t := univ) fun r _ => mt ((X.snd Y).mem_pt (b r).mem).2 (hb r)) n, LinearMap.mem_range.1 ?_⟩
  rw [mul_smul, mul_smul, ← f.expand m, smul_sum]
  refine sum_mem fun r k => ?_
  rw [smul_comm, ← prod_erase_mul _ _ k, mul_smul, ← LinearMap.map_smulₛₗ, ← q, ← thicken_toThickening₂]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨_, rfl⟩)

theorem thicken_eq_zero {ι : Type} (u : ι → (E ⟶ F)) (inj : ∀ m, (∀ i, u i m = 0) → m = 0) {d ξ} (m : ξ ∈ ((thicken p (e.thick t)).obj E).deg d)
    (good : ((thicken p (e.thick t)).obj E).Good d) (null : ∀ i, (thicken p (e.thick t)).map (u i) ξ = 0) : ξ = 0 := by
  refine good.eq_zero m (one_smul (X.prod Y).A ξ ▸ Mod.apply_mem_torsion (Mod.ofElement _ m) (fun z c => ?_) 1)
  obtain ⟨g, h, w, f, s, hs, n⟩ := exists_local_frame p t z d.1
  have m' := Mod.smul_mem' _ ((X.fst Y).map_mem hs) m (l := (g, d.2)) (Prod.ext (sub_add_cancel ..) (zero_add _))
  refine ⟨_, n, (smul_comm _ (c : (X.prod Y).A) ξ).trans (smul_eq_zero_of_right _ ?_)⟩
  rw [mul_smul, ← f.expand m']
  exact sum_eq_zero fun r _ => by
    rw [inj _ fun i => (f.eval_map m' (u i) r).symm.trans (by rw [LinearMap.map_smul, null, smul_zero, map_zero]), map_zero, smul_zero]

variable [e' : Embedded Y T]

variable (p) in
theorem exists_good_thicken (pos : ∀ g ∈ e.cone, p.deg g ∈ e'.cone) : ∃ c c', ∀ t g h, g - e.unit c - e.unit t ∈ e.cone → ∀ (E : Y.Mod) [Module.Finite Y.A E],
    e'.GoodFrom E (h - e'.unit c' - p.deg (e.unit t)) → ((thicken p (e.thick t)).obj E).Good (g, h) := by
  have := base.noetherian
  obtain ⟨c, c', thick⟩ := exists_good_thick p pos
  obtain ⟨r, good⟩ := exists_good_functor e' (X.prod Y)
  refine ⟨c, c' + r, fun t g h hg E _ hE => good (thicken p (e.thick t)) _ (h - e'.unit c' - p.deg (e.unit t)) (shortExact_map _ exactOn_thicken)
    (fun d m => ?_) (fun π onto => ?_) E (hE.up (zero_mem _) (by rw [e'.unit_plus]; abel))⟩
  · let i := (X.snd Y).pullLine (-d)
    have := (thick t g (h - d) hg (by convert m using 1; abel) ((e.thick t).map (cross p).ring * ⊤) (Ideal.mul_top _)).2
    refine Mod.Good.retract (N := ((X.prod Y).O.twist ((X.snd Y).deg (-d))).modIdeal ((e.thick t).map (cross p).ring))
      ((Mod.good_twist (M := (X.prod Y).O.quot ((e.thick t).map (cross p).ring * ⊤))).2 (by convert this using 1; exact Prod.ext (add_zero g) (sub_eq_add_neg h d).symm))
      (Mod.modIdealMap i.hom _) (Mod.modIdealMap i.inv _) ((Submodule.mkQ_surjective _).forall.2 fun m => congrArg (Submodule.mkQ _) (Mod.inv_hom_apply i m))
  · rintro _ ⟨ξ, m, rfl⟩
    obtain ⟨f, rfl⟩ := pull_onto π (onto h (by convert add_mem (e'.unit_mem_cone c') (pos _ (e.unit_mem_cone t)) using 1; abel)) m
    exact ⟨Submodule.mkQ _ f, rfl⟩

variable (X Y) in
theorem exists_good_pull : ∃ c c', ∀ g h, g - e.unit c ∈ e.cone → ∀ (E : Y.Mod) [Module.Finite Y.A E], e'.GoodFrom E (h - e'.unit c') →
    ((X.snd Y).pull E).Good (g, h) := by
  have := base.noetherian
  have := base.flat
  obtain ⟨c, o⟩ := (Embedded.prod (e := e) (e' := e')).exists_goodFrom (X.prod Y).O
  obtain ⟨r, good⟩ := exists_good_functor e' (X.prod Y)
  have flat : (X.snd Y).ring.Flat := .comp ((RingHom.flat_algebraMap_iff (R := Y.A) (S := Y.A ⊗[k] X.A)).2 inferInstance)
    (.of_bijective (f := (Algebra.TensorProduct.comm k Y.A X.A).toRingHom) (AlgEquiv.bijective _))
  refine ⟨c ∘ .inl, c ∘ .inr + r, fun g h hg E _ hE => good (X.snd Y).pullFunctor _ (h - e'.unit (c ∘ .inr)) (fun i π _ s => ?_)
    (fun d m => ?_) (fun π onto _ m => pull_onto π (onto h (by simp)) m) E (hE.up (zero_mem _) (by rw [e'.unit_plus]; abel))⟩
  · exact .of_on (.of_null fun m z => have ⟨n, q⟩ := ((X.snd Y).pullLin_exact_of_flat flat i.hom.exact_subtype_ker_map m).1 z
      fun a h => (((Mod.injOn_univ i).1 (s.injOn _)).pull (X.snd Y) n a h).imp fun _ z => by rw [← q, ← LinearMap.map_smul, z, map_zero])
      ((s.exactOn .univ).pull (X.snd Y) (s.surjOn _)) ((s.surjOn .univ).pull (X.snd Y))
  · refine (Mod.good_congr _ (Mod.equiv ((X.snd Y).pullLine (-d))).bijective).2 (Mod.good_twist.2 (o.at (e.mem_cone_prod.2 ⟨?_, ?_⟩)))
    · exact Set.mem_of_eq_of_mem (congrArg (· - e.unit (c ∘ .inl)) (add_zero g)) hg
    · exact Set.mem_of_eq_of_mem (show h + -d - e'.unit (c ∘ .inr) = _ by abel) m

end GaussianVarieties.Jets
