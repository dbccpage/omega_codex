import Gln.GaussianModel.FormsAsCovers.Period.Local.Torsion
import Gln.GaussianModel.AllRanks.Complexes.SheafInvariance

noncomputable section

namespace FormsAsCovers.Period.Local
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Function CochainComplex FormsAsCovers.Tests.Mods

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {φ : Hom 𝔸' 𝔸} {R : Type} [Ring R] {y y' : Axes.Form 𝒜'} {z z' : Axes.Form 𝒜}

theorem exists_mem {a t} (h : t ∈ 𝒜 a) (d : z.x ∣ t) : ∃ s ∈ 𝒜 (a - z.g), t = z.x * s := by
  obtain ⟨s, e⟩ := d
  have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := s) (j := a - z.g) z.mem
  rw [add_sub_cancel, ← e, DirectSum.decompose_of_mem_same 𝒜 h] at this
  exact ⟨_, SetLike.coe_mem _, this⟩

theorem exists_quot {x : B} (c : ∀ y, Commute x y) : ∃ (C : Type) (_ : Ring C) (π : B →+* C), ∀ s t, π s = π t ↔ x ∣ s - t := by
  have e t : t ∈ Ideal.span {x} ↔ x ∣ t := Ideal.mem_span_singleton'.trans (exists_congr fun _ => by rw [(c _).eq, eq_comm])
  have : (Ideal.span {x}).IsTwoSided := ⟨fun b m => (e _).2 (((e _).1 m).mul_right b)⟩
  exact ⟨_, _, Ideal.Quotient.mk (.span {x}), fun _ _ => Ideal.Quotient.eq.trans (e _)⟩

variable (φ y z) in
structure Sends : Prop where
  deg : φ.deg y.g = z.g
  ring : φ.ring y.x = z.x

theorem Sends.pow (h : Sends φ y z) (n : ℕ) : Sends φ (y ^ n) (z ^ n) := ⟨by simp [h.1], (map_pow φ.ring y.x n).trans (congrArg (· ^ n) h.2)⟩

variable (φ y z) in
structure Agrees (a : G') : Prop where
  onto : ∀ t ∈ 𝒜 (φ.deg a), ∃ s ∈ 𝒜' a, z.x ∣ φ.ring s - t
  inj : ∀ s ∈ 𝒜' a, z.x ∣ φ.ring s → y.x ∣ s

variable (φ y z) in
structure Completes : Prop where
  sends : Sends φ y z
  left : IsRegular y
  right : IsRegular z
  agrees (g) : ∀ᶠ j : ℕ in .atTop, Agrees φ y z (j • 𝔸'.h + g)

theorem Completes.pow (h : Completes φ y z) (n : ℕ) (g) : ∀ᶠ j : ℕ in .atTop, Agrees φ (y ^ n) (z ^ n) (j • 𝔸'.h + g) := by
  induction n generalizing g with
  | zero => rw [pow_zero, pow_zero]; exact .of_forall fun _ => ⟨fun _ _ => ⟨0, zero_mem _, one_dvd _⟩, fun _ _ _ => one_dvd _⟩
  | succ n ih =>
    filter_upwards [h.agrees g, ih (g - y.g)] with j p q
    rw [← add_sub_assoc] at q
    rw [pow_succ', pow_succ']
    generalize j • 𝔸'.h + g = a at p q
    have deg : φ.deg (a - y.g) = φ.deg a - z.g := by rw [map_sub, h.sends.1]
    refine ⟨fun t m => ?_, fun s m d => ?_⟩
    · obtain ⟨s, k, d⟩ := p.onto t m
      obtain ⟨t', m, e⟩ := exists_mem (sub_mem (φ.mem _ _ k) m) d
      obtain ⟨s', k', d⟩ := q.onto t' (deg ▸ m)
      refine ⟨s - y.x * s', sub_mem k (by simpa using SetLike.mul_mem_graded y.mem k'), ?_⟩
      rw [map_sub, sub_right_comm, e, map_mul, h.sends.2, ← mul_sub]
      exact mul_dvd_mul_left _ (dvd_sub_comm.1 d)
    obtain ⟨t, k, e⟩ := exists_mem (φ.mem _ _ m) d
    obtain ⟨s, o, rfl⟩ := exists_mem m (p.inj s m (dvd_of_mul_right_dvd d))
    refine mul_dvd_mul_left _ (q.inj s o ⟨t, sub_eq_zero.1 (h.right _ _ (sub_mem (φ.mem _ _ o) ?_) ?_)⟩)
    · convert SetLike.mul_mem_graded (z ^ n).mem k using 2; rw [deg, mul_g]; abel
    · rw [mul_sub, ← mul_assoc, ← mul_x, ← e, map_mul, h.sends.2, sub_self]

theorem bijOn_counit (h : ∀ g, ∃ j : ℕ, Agrees φ y z (j • 𝔸'.h + g)) {N : GrMod 𝒜' (ModuleCat.{0} R)} {i} (inv : Inverts 𝔸'.h (𝔸'.x i) N) (n) :
    (∀ u, ElementKilledByForm z (φ.coindObj N) (φ.deg n) u → (φ.coindCounit N).app n u = 0 → u = 0) ∧
      ∀ v, ElementKilledByForm y N n v → ∃ u, ElementKilledByForm z (φ.coindObj N) (φ.deg n) u ∧ (φ.coindCounit N).app n u = v := by
  obtain ⟨C, _, π, ker⟩ := exists_quot z.central
  have mul {a b c x y} (p : x ∈ 𝒜' (c - b)) (q : y ∈ 𝒜' (b - a)) : x * y ∈ 𝒜' (c - a) := sub_add_sub_cancel c b a ▸ SetLike.mul_mem_graded p q
  have ex (k : G') : ∃ (g : G') (x : B'), x ∈ 𝒜' g ∧ (∀ y, Commute x y) ∧ Inverts g x N ∧ Agrees φ y z (g + k - n) := by
    obtain ⟨j, o⟩ := h (k - n)
    have m := SetLike.pow_mem_graded j (𝔸'.mem i)
    exact ⟨_, _, m, fun y => (𝔸'.central i y).pow_left j, (inverts_iff m).2 (inv.bijective (𝔸'.mem i) j), by rwa [add_sub_assoc]⟩
  choose g x mem comm iso ag using ex
  have mt k (t : 𝒜 (φ.deg k - φ.deg n)) : φ.ring (x k) * t ∈ 𝒜 (φ.deg (g k + k - n)) := by
    simpa [add_sub_assoc] using SetLike.mul_mem_graded (φ.mem _ _ (mem k)) t.2
  choose s ms es using fun k t => (ag k).onto _ (mt k t)
  replace mem k a : x k ∈ 𝒜' (g k + a - a) := by simpa using mem k
  have bij k a : Bijective (N.act a (g k + a) (x k)) := (ConcreteCategory.isIso_iff_bijective _).1 (iso k _ _ rfl)
  have mz : z.x ∈ 𝒜 (z.g + φ.deg n - φ.deg n) := by simpa using z.mem
  refine ⟨fun u d e => Subtype.ext <| funext fun k => AddMonoidHom.ext fun t => (bij k k).1 ?_, fun v d => ?_⟩
  · obtain ⟨c, m, w⟩ := exists_mem (sub_mem (φ.mem _ _ (ms k t)) (mt k t)) (es k t)
    have := φ.coind_act mz u (g k + k) ⟨c, by convert m using 2; rw [map_sub]; abel⟩
      (⟨_, map_sub φ.deg .. ▸ φ.mem _ _ (ms k t)⟩ - ⟨_, map_sub φ.deg .. ▸ mt k t⟩) (w.trans (z.central _))
    replace this := this.trans (map_sub (u.1 (g k + k)) _ _)
    rw [d, u.2 _ _ _ (mem k k) t ⟨φ.ring (x k) * t, _⟩ rfl] at this
    exact (sub_eq_zero.1 this.symm).symm.trans ((u.2 _ _ _ (ms k t) _ _ (mul_one _).symm).trans ((congrArg _ e).trans ((map_zero _).trans (map_zero _).symm)))
  simp only [← ker] at es
  have inj {m s t} (a : s ∈ 𝒜' (m - n)) (b : t ∈ 𝒜' (m - n)) (e : π (φ.ring s) = π (φ.ring t)) : N.act n m s v = N.act n m t v := (bij m m).1 <| by
    rw [act_act N a, act_act N b]
    simpa [sub_eq_zero] using d.eq_zero ((ag m).inj _ (sub_mem (mul (mem m m) a) (mul (mem m m) b)) (by simp [← ker, e])) (g m + m)
  choose u e using fun k t => (bij k k).2 (N.act n _ (s k t) v)
  have rel {k m y y'} (t : 𝒜 (φ.deg k - φ.deg n)) (a : y ∈ 𝒜' (m - k)) (b : y' ∈ 𝒜' (m - n)) (w : π (φ.ring y') = π (φ.ring y * t)) :
      N.act k m y (u k t) = N.act n m y' v := (bij k m).1 <| by
    rw [act_act N a, comm, ← act_act N (mem k k), e, act_act N (ms k t), act_act N b]
    exact inj (mul (c := g k + m) (by simpa using a) (ms k t)) (mul (mem k m) b) (by simp only [map_mul, es, w, ← mul_assoc, (((comm k y).map φ.ring).map π).eq])
  refine ⟨⟨fun k => .mk' (u k) fun t t' => (bij k k).1 ?_, fun k m y a t t' w => (bij m m).1 ?_⟩, fun b => ?_, ?_⟩
  · rw [rel _ (mem k k) (add_mem (ms k t) (ms k t')) (by simp [es, mul_add])]; simp [e]
  · exact (e m t').trans ((rel t (mul (mem m m) a) (ms m t') (by simp [es, w, mul_assoc])).symm.trans (act_act N a ..).symm)
  · obtain rfl | ne := eq_or_ne (z.g + φ.deg n) b
    swap; rw [GrMod.act_of_ne _ z.mem ne]; rfl
    rw [GrMod.mk'_act mz]
    exact Subtype.ext <| funext fun k => AddMonoidHom.ext fun t => (bij k k).1 <|
      (rel _ (mem k k) (zero_mem _) (by simp [(ker z.x 0).2 (by simp)])).trans (by simp)
  · have o : 1 ∈ 𝒜' (n - n) := sub_self n ▸ SetLike.one_mem_graded 𝒜'
    exact congr($(N.act_one n) _).symm.trans ((rel _ o o (congrArg π (mul_one _).symm)).trans congr($(N.act_one n) v))

variable (φ z R) in
def counit : (φ.coind R ⋙ tor R z) ⋙ φ.res R ⟶ 𝟭 _ := ⟨fun N => (φ.res R).map ((torι R z).app _) ≫ φ.coindCounit N, fun _ _ _ => rfl⟩

theorem isIso_add {C : Type 1} [Category.{0} C] [Preadditive C] {T : C ⥤ C} [T.Additive] (ε : T ⟶ 𝟭 C) {X M N : C} {p : X ⟶ M} {s} {p' : X ⟶ N} {s'}
    (e : p ≫ s + p' ≫ s' = 𝟙 X) (a : IsIso (ε.app M)) (b : IsIso (ε.app N)) : IsIso (ε.app X) := by
  suffices ∀ ε : ∀ X, T.obj X ⟶ X, (∀ {X Y} (f : X ⟶ Y), T.map f ≫ ε Y = ε X ≫ f) → IsIso (ε M) → IsIso (ε N) → IsIso (ε X) from this ε.app (ε.naturality ·) a b
  intro ε nat _ _
  exact ⟨p ≫ inv (ε _) ≫ T.map s + p' ≫ inv (ε _) ≫ T.map s', by simpa [← reassoc_of% nat p, ← reassoc_of% nat p'] using T.congr_map e, by simp [nat, e]⟩

namespace Completes
variable (h : Completes φ y z)
include h

theorem isIso_counit {N : GrMod 𝒜' (ModuleCat.{0} R)} {i} (inv : Inverts 𝔸'.h (𝔸'.x i) N) (nil : nilp R y.x N) : IsIso ((counit φ R z).app N) :=
  (GrMod.isIso_iff _).2 fun n =>
    have k m := bijOn_counit (fun g => (h.pow m g).exists) inv n
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun ⟨u, m, d⟩ e => Subtype.ext ((k m).1 u d e), fun v =>
      let ⟨m, d⟩ := nil n v; let ⟨u, d, e⟩ := (k m).2 v d; ⟨⟨u, m, d⟩, e⟩⟩

theorem isIso_cech {K : GradedComplex 𝒜' R} (nil : ∀ n, nilp R y.x (K.X n)) (l : List (Fin (r + 1))) (n) :
    IsIso ((counit φ R z).app (((Cech.on R (l.map 𝔸'.form)).F.obj K).X n)) := by
  let Q (M : GrMod 𝒜' (ModuleCat.{0} R)) := IsIso ((torι R y).app M) ∧ IsIso ((counit φ R z).app M)
  suffices Q _ from this.2
  have add {X M N} {p : X ⟶ M} {s} {p' : X ⟶ N} {s'} (e : p ≫ s + p' ≫ s' = 𝟙 X) (a : Q M) (b : Q N) : Q X := ⟨isIso_add _ e a.1 b.1, isIso_add _ e a.2 b.2⟩
  induction l generalizing n with
  | nil =>
    have o : IsZero (((Cech.on R []).F.obj K).X n) := (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
    exact ⟨(Functor.map_isZero _ o).isIso o _, (Functor.map_isZero _ o).isIso o _⟩
  | cons i l ih =>
    have c {M} (o : nilp R y.x M) : Q (((𝔸'.form i).away R).obj M) :=
      ⟨isIso_torι (Axes.Form.nilp_away _ o), h.isIso_counit ((𝔸'.form i).inverts_away M) (Axes.Form.nilp_away _ o)⟩
    exact add (mappingCocone.id_X (Cech.Pointed.diff (Cech.on R (l.map 𝔸'.form)) ((𝔸'.form i).awayComplex R) K) n _ rfl)
      (add (HomologicalComplex.biprod_total_f ..) (ih n) (c (nil n))) (c ((nilp R y.x).prop_of_iso (@asIso _ _ _ _ _ (ih _).1) nilp_tor))

variable [Algebra ℚ R] [BigLength R]

theorem exists_model {P : GradedComplex 𝒜' R} (s : ∀ a, 𝔸'.Saturated P a) (nil : Nil y ((𝔸'.Q R).obj P)) :
    ∃ (L : GradedComplex 𝒜 R) (e : (φ.push R).obj ((𝔸.Q R).obj L) ≅ (𝔸'.Q R).obj P), (∀ n, nilp R z.x (L.X n)) ∧ ∀ (K : GradedComplex 𝒜 R) u, (∀ n, nilp R z.x (K.X n)) →
      ∃ v, (φ.push R).map v ≫ e.hom = (φ.localisationCompPushIso R).hom.app K ≫ (𝔸'.Q R).map u := by
  obtain ⟨T, e, nil, fac⟩ := exists_torsion h.left s nil
  let U := (φ.res R).mapHomologicalComplex (.up ℤ)
  obtain ⟨C, c, _, iso⟩ : ∃ (C : GradedComplex 𝒜' R) (c : T ⟶ C), IsIso ((𝔸'.Q R).map c) ∧ ∀ n, IsIso ((counit φ R z).app (C.X n)) :=
    ⟨_, (Cech.on R _).η T, (isIso_Q_iff _).2 fun j =>
      have k i := Cech.isoMod_on T (List.mem_map_of_mem (f := 𝔸'.form) (List.mem_finRange i)) j
      ⟨negligible_of_torsion fun i => (k i).1, negligible_of_torsion fun i => (k i).2⟩, h.isIso_cech nil (.finRange _)⟩
  obtain ⟨L, ε, _, tors, lift⟩ : ∃ (L : GradedComplex 𝒜 R) (ε : U.obj L ⟶ C), IsIso ε ∧ (∀ n, nilp R z.x (L.X n)) ∧
      ∀ K (u : U.obj K ⟶ C), (∀ n, nilp R z.x (K.X n)) → ∃ v, U.map v ≫ ε = u := by
    refine ⟨(torsionComplex R z).obj (((φ.coind R).mapHomologicalComplex _).obj C), ((counit φ R z).mapHomologicalComplex _).app C,
      @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ iso, fun _ => nilp_tor, fun K u o => ?_⟩
    obtain ⟨v, w⟩ := Local.exists_factor o (((φ.coindAdj R).unit.mapHomologicalComplex _).app K ≫ ((φ.coind R).mapHomologicalComplex _).map u)
    exact ⟨v, HomologicalComplex.hom_ext _ _ fun n => (((φ.coindAdj R).homEquiv _ _).symm_apply_eq (y := u.f n)).2 (HomologicalComplex.congr_hom w n)⟩
  refine ⟨L, (φ.localisationCompPushIso R).app L ≪≫ (𝔸'.Q R).mapIso (asIso ε) ≪≫ (asIso ((𝔸'.Q R).map c)).symm ≪≫ e, tors, fun K u o => ?_⟩
  obtain ⟨u', a⟩ := fac _ u fun n a m => (o n _ m).imp fun j d b => by
    by_cases k : j • y.g + a = b
    · exact congr($((K.X n).restrict_act _ _ φ.mem (y.pow_mem j (eq_sub_of_add_eq k))) m).trans (by rw [map_pow, h.sends.2]; exact d _)
    · rw [GrMod.act_of_ne _ (y.pow_mem j rfl) k]; rfl
  obtain ⟨v, b⟩ := lift K (u' ≫ c) o
  refine ⟨(𝔸.Q R).map v, ((φ.localisationCompPushIso R).hom.naturality_assoc v _).trans (congrArg _ ?_)⟩
  change (𝔸'.Q R).map (U.map v) ≫ (𝔸'.Q R).map ε ≫ inv ((𝔸'.Q R).map c) ≫ e.hom = _
  rwa [← Functor.map_comp_assoc, b, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]

end Completes

variable [BigLength R] {E F : 𝔸.Large R}

theorem Sends.kills_iff (h : Sends φ y z) : Kills y (𝟙 ((φ.push R).obj E)) ↔ (φ.push R).map (E.times z.cen z.g) = 0 := by
  rw [kills_id, times, ← φ.push_toTwist R h.1 (x := y.cen) (y := z.cen) y.mem h.2]
  exact ⟨fun e => zero_of_comp_mono ((φ.pushTwist R _ _ h.1).app E).hom e, fun e => (e =≫ _).trans zero_comp⟩
theorem Sends.kills (h : Sends φ y z) (k : Kills z (𝟙 E)) : Kills y (𝟙 ((φ.push R).obj E)) := by rw [h.kills_iff, kills_id.1 k, Functor.map_zero]
theorem Sends.nil (h : Sends φ y z) (k : Nil z E) : Nil y ((φ.push R).obj E) := nil_iff.2 ((nil_iff.1 k).imp fun n => (h.pow n).kills)

variable (z) in
def IsTorsion (E : 𝔸.Large R) : Prop := ∃ K : GradedComplex 𝒜 R, (∀ n, nilp R z.x (K.X n)) ∧ Nonempty ((𝔸.Q R).obj K ≅ E)

namespace Completes
variable (h : Completes φ y z) [Algebra ℚ R]
include h

theorem isTorsion (k : Nil z E) : IsTorsion z E := by
  obtain ⟨P, s, ⟨i⟩⟩ := exists_saturated E
  obtain ⟨K, e, o, -⟩ := exists_torsion h.right s ((nilClass z).iso i k)
  exact ⟨K, o, ⟨e ≪≫ i.symm⟩⟩

theorem full (a : IsTorsion z E) (b : Nil z F) (f : (φ.push R).obj E ⟶ (φ.push R).obj F) : ∃ g, (φ.push R).map g = f := by
  obtain ⟨⟨K, k, ⟨i⟩⟩, L, l, ⟨j⟩⟩ := And.intro a (h.isTorsion b)
  suffices ∀ f, ∃ g : (𝔸.Q R).obj K ⟶ (𝔸.Q R).obj L, (φ.push R).map g = f by
    obtain ⟨g, e⟩ := this ((φ.push R).map i.hom ≫ f ≫ (φ.push R).map j.inv)
    exact ⟨i.inv ≫ g ≫ j.hom, by simp only [Functor.map_comp, e, Category.assoc, Iso.map_inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id]⟩
  intro f
  let q K : (φ.push R).obj ((𝔸.Q R).obj K) ≅ (𝔸'.Q R).obj (((φ.res R).mapHomologicalComplex _).obj K) := (φ.localisationCompPushIso R).app K
  obtain ⟨P, u, s, _, w, sat⟩ := exists_left_fraction ((q K).inv ≫ f ≫ (q L).hom)
  obtain ⟨M, e, -, lift⟩ := h.exists_model sat ((nilClass y).iso (q L ≪≫ asIso ((𝔸'.Q R).map s)) (h.sends.nil ((nilClass z).iso j.symm b)))
  obtain ⟨u', a : _ = (q K).hom ≫ _⟩ := lift K u k
  obtain ⟨s', b : _ = (q L).hom ≫ _⟩ := lift L s l
  rw [← Iso.eq_comp_inv] at a b
  have : IsIso s' := isIso_of_push φ (by rw [b]; infer_instance)
  refine ⟨u' ≫ inv s', ?_⟩
  rw [Functor.map_comp, Functor.map_inv, IsIso.comp_inv_eq]
  simp only [a, b, ← w, Category.assoc, Iso.hom_inv_id_assoc]

theorem kills (a : IsTorsion z E) (s : Sends φ y' z') (c : Nil z (Descent.cone (E.times z'.cen z'.g))) (k : Kills y' (𝟙 ((φ.push R).obj E))) : Kills z' (𝟙 E) := by
  obtain ⟨p, t⟩ := (Descent.tri_cone (E.times z'.cen z'.g)).inv
  obtain ⟨v, w⟩ := (t.map (φ.push R)).lift (𝟙 _) ((Category.id_comp _).trans (s.kills_iff.1 k))
  obtain ⟨v, rfl⟩ := h.full a c.shift v
  have : IsIso (v ≫ p) := isIso_of_push φ (by rw [Functor.map_comp, w]; infer_instance)
  exact kills_id.2 (zero_of_epi_comp (v ≫ p) (by rw [Category.assoc, t.zero, comp_zero]))

theorem exists_lift {E : 𝔸'.Large R} (k : Nil y E) : ∃ F, Nil z F ∧ Nonempty ((φ.push R).obj F ≅ E) := by
  obtain ⟨P, s, ⟨i⟩⟩ := exists_saturated E
  obtain ⟨K, e, o, -⟩ := h.exists_model s ((nilClass y).iso i k)
  exact ⟨_, nil_iff.2 ((nil_iff.1 k).imp fun n k => h.kills ⟨K, o, ⟨.refl _⟩⟩ (h.sends.pow n) (nil_iff.2 ⟨n + n, pow_add z n n ▸ kills_cone ..⟩)
    (kills_iso (i ≪≫ e.symm) k)), ⟨e ≪≫ i.symm⟩⟩

end Completes
end FormsAsCovers.Period.Local
