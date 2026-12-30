import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

namespace Sum

variable {R : Type} [CommRing R] {ι : Type}

theorem pi_bij {K : PerfectRingCohomology.Cx.{1} R} {L : ι → PerfectRingCohomology.Cx.{1} R} (φ : ∀ t, PerfectRingCohomology.Cx.Hom (RingHom.id R) K (L t))
    (h : ∀ n, Bijective fun (x : K.X n) t => (φ t).f n x) (n : ℕ) : Bijective fun (x : K.H n) t => (φ t).H n x := by
  refine ⟨(injective_iff_map_eq_zero (LinearMap.pi fun t => (φ t).H n)).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := K.cl_surj n x
    have hz (t) : (φ t).f n z.1 ∈ (L t).B n := ((L t).cl_eq_zero _).1 (congrFun hx t)
    refine (K.cl_eq_zero z).2 ?_
    cases n with
    | zero => exact (h 0).1 (funext fun t => Eq.trans (hz t) (map_zero _).symm)
    | succ n =>
      have hz' (t) : ∃ y, (L t).d n y = (φ t).f (n + 1) z.1 := hz t
      choose y hy using hz'
      obtain ⟨x, rfl⟩ := (h n).2 y
      exact ⟨x, (h _).1 (funext fun t => ((φ t).comm n x).trans (hy t))⟩
  · choose z hz using fun t => (L t).cl_surj n (y t)
    obtain ⟨x, hx⟩ := (h n).2 fun t => (z t).1
    have d : K.d n x = 0 := (h _).1 (funext fun t =>
      ((φ t).comm n x).trans ((congrArg ((L t).d n) (congrFun hx t)).trans (Eq.trans (z t).2 (map_zero _).symm)))
    exact ⟨K.cl n ⟨x, d⟩, funext fun t => (congrArg ((L t).cl n) (Subtype.ext (congrFun hx t))).trans (hz t)⟩

theorem sections {A : ι → Type 1} {B : Type 1} (Φ : ∀ t, A t → B) (h : Bijective fun a : Σ t, A t => Φ a.1 a.2) (M : B → Type) :
    Bijective fun (x : ∀ b, M b) t a => x (Φ t a) := by
  refine ⟨fun x x' e => funext fun b => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := h.2 b
    exact congrFun (congrFun e a.1) a.2
  · obtain ⟨x, hx⟩ := (Equiv.piCongrLeft M (Equiv.ofBijective _ h)).symm.surjective fun a => y a.1 a.2
    exact ⟨x, funext fun t => funext fun a => congrFun hx ⟨t, a⟩⟩

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {J : Type} [Category.{0} J]

theorem mk_eq {P : C ⥤ Type} (s : J ⥤ C) (x x' : ∀ i, P.obj (s.obj i)) (e : ∀ {i j} (u : i ⟶ j), P.map (s.map u) (x i) = x j)
    (e' : ∀ {i j} (u : i ⟶ j), P.map (s.map u) (x' i) = x' j) (h : x = x') : Cech.mk s x e = Cech.mk s x' e' := by
  subst h
  rfl

theorem eq_mk {P : C ⥤ Type} (s : J ⥤ P.Elements) : ∃ (a : J ⥤ C) (x : ∀ i, P.obj (a.obj i))
    (e : ∀ {i j} (u : i ⟶ j), P.map (a.map u) (x i) = x j), s = Cech.mk a x e :=
  ⟨s ⋙ Functor.Elements.π P, fun i => (s.obj i).2, fun u => (s.map u).2, rfl⟩

variable {Q : ι → C ⥤ Type} {P : C ⥤ Type} (w : ∀ t, Q t ⟶ P)

theorem chains (h : ∀ c, Bijective fun z : Σ t, (Q t).obj c => ((w z.1).app c z.2 : P.obj c)) (q : ℕ) :
    Bijective fun a : Σ t, Fin (q + 1) ⥤ (Q t).Elements => a.2 ⋙ NatTrans.mapElements (w a.1) := by
  refine ⟨?_, fun s => ?_⟩
  · rintro ⟨t, s⟩ ⟨t', s'⟩ e
    obtain ⟨a, x, ex, rfl⟩ := eq_mk s
    obtain ⟨a', x', ex', rfl⟩ := eq_mk s'
    obtain rfl : a = a' := congrArg (· ⋙ Functor.Elements.π P) e
    have k (i) : (⟨t, x i⟩ : Σ t, (Q t).obj (a.obj i)) = ⟨t', x' i⟩ := by
      have e' : P.elementsMk _ ((w t).app _ (x i)) = P.elementsMk _ ((w t').app _ (x' i)) := congrArg (·.obj i) e
      exact (h _).1 (eq_of_heq (Functor.Elements.mk.inj e').2)
    obtain rfl : t = t' := congrArg Sigma.fst (k 0)
    obtain rfl : x = x' := funext fun i => eq_of_heq (Sigma.mk.inj (k i)).2
    rfl
  · obtain ⟨a, x, ex, rfl⟩ := eq_mk s
    obtain ⟨⟨t, y⟩, hy⟩ := (h _).2 (x 0)
    have n {i j : Fin (q + 1)} (u : i ⟶ j) : (Q t).map (a.map u) ((Q t).map (a.map (homOfLE (Fin.zero_le i))) y) =
        (Q t).map (a.map (homOfLE (Fin.zero_le j))) y := by
      rw [← Functor.map_comp_apply, ← a.map_comp]
      rfl
    have l (i : Fin (q + 1)) : (w t).app _ ((Q t).map (a.map (homOfLE (Fin.zero_le i))) y) = x i :=
      (NatTrans.naturality_apply (w t) _ y).trans ((congrArg (P.map _) hy).trans (ex _))
    exact ⟨⟨t, Cech.mk a _ n⟩, mk_eq a _ x (fun u => (congrArg (P.map (a.map u)) (l _)).trans ((ex u).trans (l _).symm)) ex (funext l)⟩

def pull (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (u : G ⋙ F ⟶ F') :
    PerfectRingCohomology.Cx.Hom (RingHom.id R) (barCochainComplex F) (barCochainComplex F') :=
  barMap G (fun c => (u.app c).hom) fun a x => NatTrans.naturality_apply u a x

theorem bar_lin (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (u : G ⋙ F ⟶ F') (q : ℕ) (x) :
    barEqv F' q ((pull G u).H q x) = CoefA.lin G F F' u q (barEqv F q x) := by
  have n {c c' : C'} (a : c ⟶ c') (x) : (u.app c').hom ((G ⋙ F).map a x) = F'.map a ((u.app c).hom x) := NatTrans.naturality_apply u a x
  have e : semiMk (fun c => (u.app c).hom) n = (ab R).map u :=
    NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl))
  exact (barEqv_nat G (fun c => (u.app c).hom) n q x).trans
    (congrArg (CoefA.po (q := q) (CoefA.rz G (Y := (ab R).obj F) (barEqv F q x))) e)

theorem lin_bij {D : ι → Type 1} [∀ t, Category.{0} (D t)] (G : ∀ t, D t ⥤ C) {F : C ⥤ ModuleCat.{0} R} {F' : ∀ t, D t ⥤ ModuleCat.{0} R}
    (u : ∀ t, G t ⋙ F ⟶ F' t) (h : ∀ n, Bijective fun (x : (barCochainComplex F).X n) t => (pull (G t) (u t)).f n x) (q : ℕ) :
    Bijective fun x t => CoefA.lin (G t) F (F' t) (u t) q x := by
  refine (Bijective.of_comp_iff _ (barEqv F q).bijective).1 ?_
  have b := (Bijective.piMap fun t => (barEqv (F' t) q).bijective).comp (pi_bij (fun t => pull (G t) (u t)) h q)
  exact (congrArg Bijective (funext fun x => funext fun t => bar_lin (G t) (u t) q x)).mp b

theorem elements (h : ∀ c, Bijective fun z : Σ t, (Q t).obj c => ((w z.1).app c z.2 : P.obj c)) (F : C ⥤ ModuleCat.{0} R) (q : ℕ) :
    Bijective fun x t => CoefA.lin (NatTrans.mapElements (w t)) (Functor.Elements.π P ⋙ F) (Functor.Elements.π (Q t) ⋙ F)
      (𝟙 (Functor.Elements.π (Q t) ⋙ F)) q x :=
  lin_bij (fun t => NatTrans.mapElements (w t)) (F := Functor.Elements.π P ⋙ F) (F' := fun t => Functor.Elements.π (Q t) ⋙ F)
    (fun t => 𝟙 (Functor.Elements.π (Q t) ⋙ F)) (fun n => sections (fun t (s : Fin (n + 1) ⥤ (Q t).Elements) => s ⋙ NatTrans.mapElements (w t))
      (chains w h n) fun s => F.obj (s.obj (Fin.last n)).1) q

end Sum

theorem sum (p : ℕ) [Fact p.Prime] : St_Sum p := fun Q _ w h K _ q tw =>
  (HasTwist.pi (M := fun t n => ((K n).on (Q t)).H q) tw).comap
    (fun n => ⟨LinearMap.pi fun t => (((w t).res (K n)).H q).f, fun g x => funext fun t => (((w t).res (K n)).H q).comm g x⟩)
    ⟨0, fun n => isoUp_of_bijective (Sum.elements (fun t => (w t).f) h (K n).F q)⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
