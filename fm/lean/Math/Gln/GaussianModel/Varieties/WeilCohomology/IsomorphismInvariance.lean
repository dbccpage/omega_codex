import Gln.GaussianModel.Varieties.WeilCohomology.Pullback
import Gln.GaussianModel.Varieties.CycleClasses.BoundedFamilies

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory RamanujanBound GaussianFoundations.Laurent GaussianCohomology Function MvPolynomial Super GaussianVarieties.Statement

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {W : Obj} {X Y : Factor} {Γ : Set W.Pt} {p : W ⟶ obj X} {q : W ⟶ obj Y}

def ideal (Γ : Set W.Pt) : Ideal W.var.A := .span {a | (∃ g, a ∈ W.var.deg g) ∧ ∀ v ∈ Γ, v.eval a = 0}

instance : W.var.Homog (ideal Γ) := W.var.homog_span fun _ m => m.1

theorem mem_ideal {a g} (m : a ∈ W.var.deg g) : a ∈ ideal Γ ↔ ∀ v ∈ Γ, v.eval a = 0 :=
  ⟨fun h v k => (Ideal.span_le (I := RingHom.ker v.eval)).2 (fun _ h => h.2 v k) h, fun h => Ideal.subset_span ⟨⟨g, m⟩, h⟩⟩

theorem exists_pow_smul {V : RamanujanBound.Variety Qbar} {M : V.Mod} {s t : V.Form} {n : ℕ} {g} (h : ∀ y ∈ V.supp M, s.val ∉ y.ideal → t.val ∉ y.ideal) {σ : M.H 0}
    (m : σ ∈ (M.H 0).deg g) (z : t.val ^ n • σ = 0) : ∃ r : ℕ, s.val ^ r • σ = 0 := by
  have := (M.H 0).homog_span (s := {σ}) (by simpa using ⟨g, m⟩)
  obtain ⟨r, l⟩ := ((M.H 0).sub (.span V.A {σ})).exists_pow_le_annihilator (I := .span {s.val}) (Submodule.fg_span_singleton _) fun y k =>
    (Ideal.span_singleton_le_iff_mem _).2 <| by_contra fun o => by
      have e {a : V.A} (z : a • σ = 0) : a ∈ y.ideal := Variety.supp_eq_zeros.le k ((Submodule.mem_annihilator_span_singleton σ a).2 z)
      obtain ⟨a, n, z⟩ := Variety.exists_smul_H y.ideal.primeCompl (fun m => (Variety.notMem_supp.1 (h y · o (y.isPrime.mem_of_pow_mem _ (e z))) m).imp
        fun _ h => ⟨h.1, h.2 ▸ zero_mem _⟩) σ
      exact n (e z)
  exact ⟨r, (V.torsion_H M).le fun a i => ⟨r, by
    rw [smul_smul, ← mul_pow, mul_comm]
    exact (Submodule.mem_annihilator_span_singleton σ _).1 (l (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) i) r))⟩⟩

theorem isoOn_of_deg {V : RamanujanBound.Variety Qbar} {M N : V.Mod} (u : M ⟶ N) (inj : ∀ g, ∀ a ∈ M.deg g, u a = 0 → a = 0)
    (surj : ∀ (x : V.Point) g, ∀ σ ∈ N.deg g, ∃ a ∉ x.ideal, ∃ m, u m = a • σ) : V.IsoOn .univ u.hom :=
  Variety.isoOn_iff.2 ⟨(Variety.Mod.injOn_iff u).2 fun x _ _ z => ⟨1, x.ideal.one_notMem, (one_smul ..).trans (M.le_of_homog (S := u.hom.ker) (T := ⊥) inj z)⟩,
    (Variety.Mod.surjOn_iff u).2 fun x _ _ => N.exists_form_of_deg (S := u.hom.range) (T := ⊤) (fun g σ m _ => surj x g σ m) trivial⟩

structure IsGraph (Γ : Set W.Pt) (p : W ⟶ obj X) (q : W ⟶ obj Y) (f : Morphism X Y) : Prop where
  mem {v} : v ∈ Γ ↔ f (image p v) = image q v
  irr {a b} : a ∈ (obj X).var.irr → b ∈ (obj Y).var.irr → p.map.ring a * q.map.ring b ∈ W.var.irr
  deg (d) : ∃ g h, p.map.deg g + q.map.deg h = d
  forms (g h) : W.var.deg (p.map.deg g + q.map.deg h) ≤ ((obj X).var.deg g).map p.map.alg.toLinearMap * ((obj Y).var.deg h).map q.map.alg.toLinearMap
  pair (x y) : ∃ v : W.Pt, v.map p.map = x ∧ v.map q.map = y

namespace IsGraph
variable {f : Morphism X Y} (G : IsGraph Γ p q f)
include G

theorem exists_chart (x : (obj X).var.Point) : ∃ (s : (obj X).var.Form) (j : Y.Var), s.val ∉ x.ideal ∧
    ∀ g (n : ℕ), ∀ b ∈ W.var.deg (p.map.deg g + n • degree q), ∃ a ∈ (obj X).var.deg (n • s.deg + g), p.map.ring s.val ^ n * b - p.map.ring a * form q j ^ n ∈ ideal Γ := by
  obtain ⟨v, l, -⟩ := x.exists_coords_ne x.ideal.one_notMem
  obtain ⟨d, φ, h, ⟨j, z⟩, o⟩ := f.regular (image (𝟙 _) v)
  obtain ⟨s, m, e⟩ : ∃ s : Y.Var → _, (∀ j, s j ∈ (obj X).var.deg (d • degree (𝟙 _))) ∧ ∀ (v : (obj X).Pt) j, v.eval (s j) = aeval (value (𝟙 _) v) (φ j) :=
    ⟨_, fun j => aeval_mem (form_mem _) ((h j).map (algebraMap ℚ Qbar)), fun v j => by rw [comp_aeval_apply, aeval_map_algebraMap]; rfl⟩
  refine ⟨⟨_, _, m j⟩, j, fun k => (on_image _ v).ne_zero (exists_value ..) (h j) z ((e ..).symm.trans ((v.mem_pt (m j)).1 (l k))), fun g n b hb => ?_⟩
  obtain ⟨a, ha, k⟩ : ∃ a ∈ (obj X).var.deg (n • d • degree (𝟙 _) + g), ∀ v ∈ Γ, v.eval (p.map.ring (s j)) ^ n * v.eval b = v.eval (p.map.ring a) * value q v j ^ n := by
    replace hb := G.forms g (n • degree (𝟙 _)) (by rwa [map_nsmul])
    refine Submodule.mul_induction_on hb ?_ fun _ _ ⟨a, m, e⟩ ⟨a', m', k⟩ =>
      ⟨a + a', add_mem m m', fun v h => by simp [mul_add, add_mul, e v h, k v h]⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨_, hc, rfl⟩
    obtain ⟨ψ, hψ : ψ.IsHomogeneous n, -, rfl⟩ := exists_poly (n := n) (by rwa [natCast_zsmul])
    refine ⟨_, SetLike.mul_mem_graded (aeval_mem m hψ) ha, fun v k => ?_⟩
    have : (v.map p.map).eval (s j) ^ n * (v.map q.map).eval (aeval (form (𝟙 _)) ψ) = value q v j ^ n * (v.map p.map).eval (aeval s ψ) := by
      simp only [comp_aeval_apply, ← aeval_smul hψ, e]
      exact congrArg (aeval · ψ) (funext fun l => (((on_image p v).map h (o _)).minor (G.mem.1 k ▸ on_image q v) j l).trans (mul_comm ..))
    simp only [AlgHom.toLinearMap_apply, map_mul]
    change v.eval (p.map.alg _) ^ n * v.eval (q.map.alg _) = _ * v.eval (p.map.alg _) at this
    change v.eval (p.map.alg _) ^ n * _ = v.eval (p.map.alg _) * v.eval (p.map.alg _) * _
    linear_combination v.eval (p.map.alg a) * this
  exact ⟨a, ha, (mem_ideal (sub_mem (SetLike.mul_mem_graded (W.var.pow_mem (p.map.map_mem (m j)) n) hb)
    (W.var.mul_mem (p.map.map_mem ha) (W.var.pow_mem (form_mem q j) n) (by simp [add_assoc])))).2 fun v h => by simp [k v h]⟩

theorem exists_chart' (x : (obj X).var.Point) : ∃ (s : (obj X).var.Form) (j : Y.Var), s.val ∉ x.ideal ∧
    (∀ y ∈ W.var.zeros (ideal Γ), p.map.ring s.val ∉ y.ideal → form q j ∉ y.ideal) ∧
    ∀ g (n : ℕ), ∀ b ∈ W.var.deg (p.map.deg g + n • degree q), ∃ a ∈ (obj X).var.deg (n • s.deg + g), p.map.ring s.val ^ n * b - p.map.ring a * form q j ^ n ∈ ideal Γ := by
  obtain ⟨s, j, n, h⟩ := G.exists_chart x
  refine ⟨s, j, n, fun y z a b => q.map.irr_not_le y ((obj Y).e.irr_le_iff.2 ⟨(), fun l => ?_⟩), h⟩
  obtain ⟨c, -, e⟩ := h 0 1 (form q l) (by simpa using form_mem q l)
  rw [pow_one, pow_one] at e
  exact (y.isPrime.mem_or_mem ((y.ideal.sub_mem_iff_left (y.ideal.mul_mem_left _ b)).1 (z e))).resolve_left a

theorem dim_le (y) (m : y ∈ W.var.zeros (ideal Γ)) : y.dim ≤ X.d := by
  refine (p.map.dim_pt_eq_iff.2 fun z l e => l.antisymm' (Variety.le_of_forms fun ⟨d, b, hb⟩ k => ?_)).ge.trans
    (((obj X).e.smooth.2.dim_le _).trans (by simp [Blocks.dim]))
  obtain ⟨s, j, o, c, h⟩ := G.exists_chart' (p.map.pt y)
  obtain ⟨g, t, rfl⟩ := G.deg d
  have u := c z (fun _ h => l (m h)) ((p.map.mem_pt s.mem).not.1 (e ▸ o))
  obtain ⟨a, ha, h⟩ := h g (t ()).toNat _ (W.var.mul_mem hb (W.var.pow_mem (form_mem q j) (-t ()).toNat) (by
    simp only [degree, add_assoc, ← map_nsmul, ← map_add]; congr 2; funext ⟨⟩; change t () + _ * 1 = _ * 1; omega))
  have : p.map.ring a ∈ y.ideal := by
    rw [← p.map.mem_pt ha, ← e, p.map.mem_pt ha]
    exact (z.isPrime.mem_or_mem ((z.ideal.sub_mem_iff_right (z.ideal.mul_mem_left _ (z.ideal.mul_mem_right _ k))).1 (l (m h)))).resolve_right (mt (z.isPrime.mem_of_pow_mem _) u)
  by_contra n
  exact y.ideal.primeCompl.mul_mem (pow_mem ((p.map.mem_pt s.mem).not.1 o) _) (y.ideal.primeCompl.mul_mem n (pow_mem (mt (@l _) u) _))
    ((y.ideal.sub_mem_iff_left (y.ideal.mul_mem_right _ this)).1 (m h))

theorem exists_affine (x : (obj X).var.Point) (j) : ∃ t : (obj X).var.Form, t.val ∉ x.ideal ∧ p.map.ring t.val * form q j ∈ W.var.irr.radical :=
  x.exists_form.imp fun _ h => ⟨h.2, Ideal.le_radical (G.irr h.1 (coord_mem_irr Y j))⟩

theorem null (i : ℕ) : (obj X).var.Null (p.map.push ((W.var.O.quot (ideal Γ)).H (i + 1))) := (Variety.Mod.null_iff _).2 <| Set.eq_empty_of_forall_notMem fun x => by
  obtain ⟨s, j, o, c, -⟩ := G.exists_chart' x
  obtain ⟨t, z, a⟩ := G.exists_affine x j
  refine Variety.Coherent.notMem_supp_push_of_cover p.map .of_finite (fun _ : Unit => p.map.form t * Variety.Form.mk _ _ (form_mem q j)) (fun _ => Variety.affine_of_mem a) ?_ (by simp)
  rintro y m rfl
  exact ⟨(), y.isPrime.mul_notMem ((p.map.mem_pt t.mem).not.1 z) (c y (Variety.supp_quot_ring.le m) ((p.map.mem_pt s.mem).not.1 o))⟩

theorem push_eq : ClassSpace.push p.map (ClassSpace.ord R (W.var.O.quot (ideal Γ))) = 1 := by
  let M := W.var.O.quot (ideal Γ)
  rw [ClassSpace.push_ord _ .of_finite, Variety.altSum_eq_first fun i => (ClassSpace.isAdditive_ord R).null (G.null i)]
  let u := p.map.pushLift (M.H 0) (obj X).var.O ((W.var.O.toQuot _ ≫ M.toH).hom.comp p.map.ring.toSemilinearMap)
    fun _ _ m => (W.var.O.toQuot _ ≫ M.toH).map_mem (p.map.map_mem m)
  have e (a) : p.map.fromPush _ (u a) = W.var.toH M (Submodule.Quotient.mk (p.map.ring a)) := p.map.fromPush_pushLift ..
  refine (ClassSpace.ord_of_isoOn u (isoOn_of_deg u (fun g a m z => ?_) fun x g σ m => ?_)).symm
  · refine eq_of_coords (X := (obj X).var) m (zero_mem _) fun v => ?_
    obtain ⟨y, k⟩ := image_surjective (f (image (𝟙 _) v))
    obtain ⟨w, rfl, rfl⟩ := G.pair v y
    obtain ⟨b, i, o⟩ := SetLike.not_le_iff_exists.1 w.relevant
    obtain ⟨n, h⟩ := Variety.toH_eq_zero.1 ((e a).symm.trans (by rw [z, map_zero])) b i
    have := (Ideal.span_le (I := RingHom.ker w.eval)).2 (fun _ h => h.2 w (G.mem.2 (by simpa using k.symm))) ((Submodule.Quotient.mk_eq_zero (ideal Γ)).1 h)
    rw [map_zero]; exact eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero n o) (by simpa using! this)
  obtain ⟨s, j, o, c, h⟩ := G.exists_chart' x
  obtain ⟨t, z, i⟩ := G.exists_affine x j
  obtain ⟨n, _, ⟨b, hb, rfl⟩, k⟩ := M.exists_mem_deg_toH_eq_pow_smul (s := p.map.form t * (Variety.Form.mk _ _ (form_mem q j))) i (p.map.fromPush_mem m)
  obtain ⟨a, ha, h⟩ := h (n • t.deg + g) n b (by convert hb using 2; simp; abel_nf)
  have d := sub_mem (Variety.Mod.smul_mem _ ((obj X).var.pow_mem s.mem n) (Variety.Mod.smul_mem _ ((obj X).var.pow_mem t.mem n) m)) (u.map_mem ha)
  obtain ⟨r, v⟩ := exists_pow_smul (M := M) (s := p.map.form s) (t := (Variety.Form.mk _ _ (form_mem q j))) (n := n) (fun y m => c y (Variety.supp_quot_ring.le m))
    (p.map.fromPush_mem d) (by
      have := congrArg (W.var.toH M) ((Submodule.Quotient.eq (ideal Γ)).2 h)
      rw [mul_comm (p.map.ring a), ← smul_eq_mul, ← smul_eq_mul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, map_smul, map_smul] at this
      simp only [map_sub, e, map_smulₛₗ, smul_sub, ← this, map_pow]
      erw [k]; simp only [Variety.Form.val_mul, Variety.Map.form_val]; module)
  have := (p.map.bijOn_fromPush _ _).injOn (Variety.Mod.smul_mem _ ((obj X).var.pow_mem s.mem r) d) (zero_mem _) (by rwa [map_smulₛₗ, map_pow, map_zero])
  exact ⟨s.val ^ r * (s.val ^ n * t.val ^ n), x.ideal.primeCompl.mul_mem (pow_mem o _) (x.ideal.primeCompl.mul_mem (pow_mem o _) (pow_mem z _)), s.val ^ r • a,
    by rw [smul_sub, sub_eq_zero] at this; rw [map_smul, mul_smul, mul_smul, this]⟩

end IsGraph

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

theorem chi_graph {Γ : Set (obj X ⊗ obj Y).Pt} {f : Morphism X Y} (G : IsGraph Γ (fst ..) (snd ..) f) {r : ℕ → ℝ} {c}
    (lim : γ.LimCl (r · • ClassSpace.ord R (Variety.Mod.quot (Variety.O _) (ideal Γ))) c) (y) :
    (toH γ c * H.pull (fst ..) (pull γ f y)).chi = (toH γ c * H.pull (snd ..) y).chi := by
  obtain ⟨n, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := Y.Var × (space (rows f)).Var))
  have θ : (space n).Var ≃ _ := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨m, dm, vm, pm⟩ := exists_refine γ (snd (obj X) (obj Y)) (fst .. ≫ matrix f) θ
  obtain ⟨u, du, vu⟩ := exists_hom (P := space n) (form (fst (obj X) (obj Y) ≫ matrix f) ∘ (θ.trans (.trans (.prodComm ..) cell))) (fun _ => form_mem ..)
    (fun v => (Equiv.surjective _).exists.1 (exists_value (fst .. ≫ matrix f) v)) (by simp)
  have d : degree m = degree (lift u (snd ..) ≫ seg _ Y) := by rw [degree_seg, lift_fst, lift_snd, dm, du, add_comm]
  have e (v) (h : v ∈ Γ) : ∀ k, value m v k = value (lift u (snd ..) ≫ seg _ Y) v k := cell.surjective.forall.2 fun (i, j) => by
    rw [value_seg, lift_fst, lift_snd, vm, vu]
    exact ((on_image _ v).minor (by rw [← G.mem.1 h, ← right_matrix]; exact (on_image (fst .. ≫ matrix f) v).parts.2 (θ i).2) (θ i).1 j).trans (mul_comm ..)
  rw [pull_apply, H.pull_pull, ← pm, ← lift_snd u (snd ..), ← H.pull_pull, ← seg_pullRight, H.pull_pull]
  generalize lift u _ ≫ _ = g at d e
  have : m.map.comp (Variety.cutMap _ (ideal Γ)) = g.map.comp (Variety.cutMap _ (ideal Γ)) := (obj _).e.hom_ext
    (fun k => Ideal.Quotient.eq.2 ((mem_ideal (sub_mem (form_mem m k.2) (d ▸ form_mem g k.2))).2 fun v h => (map_sub ..).trans (sub_eq_zero.2 (e v h k.2)))) fun _ => d
  exact chi_ext γ (fun z => congrArg Λ.chi (((z.lim.pull _).mul lim).unique ((z.lim.pull _).mul lim) fun _ => by
    simp only [mul_smul_comm, ← ClassSpace.push_cutMap_one, ← ClassSpace.push_act, ClassSpace.act_one, ClassSpace.pull_pull, this])) _

theorem chi_pull (f : Morphism X Y) (g : Morphism Y X) (l : LeftInverse g f) (r : LeftInverse f g) (d : X.d = Y.d) (y) : (pull γ f y).chi = y.chi := by
  let Γ := {v | f (image (fst ..) v) = image (snd ..) v}
  have a : IsGraph Γ (fst ..) (snd ..) f := ⟨.rfl, fun a b => Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ a) (Ideal.mem_map_of_mem _ b),
    fun d => ⟨d.1, d.2, Prod.fst_add_snd d⟩, fun g h => Submodule.map₂_le.2 fun a p b q => Set.mem_of_eq_of_mem (fst_mul_snd a b).symm
      (Submodule.mul_mem_mul ⟨a, add_zero g ▸ show a ∈ (obj X).var.deg (g + 0) from p, rfl⟩ ⟨b, zero_add h ▸ show b ∈ (obj Y).var.deg (0 + h) from q, rfl⟩), exists_pair_pt⟩
  have b : IsGraph Γ (snd ..) (fst ..) g := ⟨⟨fun h => (congrArg g h).symm.trans (l _), fun h => (congrArg f h).symm.trans (r _)⟩,
    fun p q => by rw [mul_comm]; exact a.irr q p, fun d => by simpa only [add_comm] using exists_comm.1 (a.deg d),
    fun g h => by rw [add_comm, mul_comm]; exact a.forms h g, fun x y => (a.pair y x).imp fun _ => .symm⟩
  obtain ⟨c, lim⟩ := Germs.boundedCl_iff.1 (γ.boundedCl_ord (V := Variety.Mod.quot (Variety.O _) (ideal Γ)) .of_finite fun y m => a.dim_le y (Variety.supp_quot_ring.le m))
  have one {P Q p q} {f : Morphism P Q} (G : IsGraph Γ p q f) (d : X.d = P.d) : Λ.push p.map c = 1 := (lim.push _).unique .one fun i => by
    rw [map_smul, G.push_eq, Blocks.volAt, (obj P).vol]; simp [d, smul_smul, (γ.pos i).ne']
  simpa only [← chi_push_mul, one a rfl, one b d, map_one, one_mul] using chi_graph γ a lim y

end GaussianVarieties.Weil
