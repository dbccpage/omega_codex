import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Large
open scoped ENNReal

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (P : D → Prop) {A B C X Y Z : D}

def Factors (f : X ⟶ Y) : Prop := ∃ (S : D) (a : X ⟶ S) (b : S ⟶ Y), P S ∧ a ≫ b = f

variable {P} (ext : ∀ A B C, IsExt A B C → P A → P C → P B)

include ext in
theorem Factors.ghost {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) {u : X ⟶ B} {v : B ⟶ Y} : Factors P (u ≫ g) → Factors P (f ≫ v) → Factors P (u ≫ v) := by
  rintro ⟨S, a, b, p, e⟩ ⟨S', c, d, p', e'⟩
  obtain ⟨U, q, tq⟩ := IsTri.cocone (biprod.desc g (-b))
  obtain ⟨_, ti⟩ := (IsTri.biprod B S).inv
  obtain ⟨_, f', tf, -, w⟩ := ti.octahedral_cocone tq (s := f) (by simpa)
  obtain ⟨u', hu⟩ := tq.lift (biprod.lift u a) (by simp [e])
  obtain ⟨_, tf⟩ := tf.rot
  obtain ⟨V, s, ts⟩ := IsTri.cone (biprod.lift (-c) f')
  obtain ⟨_, tp⟩ := (IsTri.biprod S' U).rot
  obtain ⟨_, _, tv, -⟩ := ts.exists_octahedron tp (by rw [biprod.lift_snd]; exact tf)
  obtain ⟨v', hv⟩ := ts.desc (biprod.desc d (q ≫ biprod.fst ≫ v)) (by simp [reassoc_of% w, e'])
  exact ⟨V, u' ≫ biprod.inr ≫ s, v', ext _ _ _ (tv.isExt.of_rot.iso₃ (shiftNegShift S (1 : ℤ))) p' p, by simp [hv, reassoc_of% hu]⟩

open Classical in
@[simps] def RankFn.factors (z : P Z) : RankFn D where
  rk f := if Factors P f then 0 else ∞
  zero := ite_eq_left ⟨Z, 0, 0, z, zero_comp⟩
  mono := by
    rintro _ _ _ _ _ g ⟨u, v, rfl⟩
    have : Factors P g → Factors P (u ≫ g ≫ v) := fun ⟨S, a, b, p, e⟩ => ⟨S, u ≫ a, b ≫ v, p, by simp [← e]⟩
    by_cases Factors P g <;> simp [*]
  ghost {_ _ _ _ _ f g} t u v := by
    have := Factors.ghost ext t (u := u) (v := v)
    by_cases Factors P (u ≫ g) <;> by_cases Factors P (f ≫ v) <;> simp [*]
end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} (𝔸 : Axes 𝒜 r)

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem sum_f_app {R ι : Type} [Ring R] {K L : GradedComplex 𝒜 R} (s : Finset ι) (f : ι → (K ⟶ L)) (n a) : ((∑ k ∈ s, f k).f n).app a = ∑ k ∈ s, ((f k).f n).app a :=
  (HomologicalComplex.eval _ _ n ⋙ GrMod.eval 𝒜 (ModuleCat.{0} R) a).map_sum f s

variable {𝔸' : Axes 𝒜' r} (φ : Hom 𝔸' 𝔸) (hφ : ∀ z y, z * φ.ring y = φ.ring y * z)

def resMul (R : Type) [Ring R] (z : B) (a b : G) : GrMod.twistF 𝒜 _ a ⋙ φ.res R ⟶ GrMod.twistF 𝒜 _ b ⋙ φ.res R where
  app M := GrMod.homMk (fun _ => M.act _ _ z) fun c d y h =>
    have m (a) : φ.ring y ∈ 𝒜 (φ.deg d + a - (φ.deg c + a)) := by rw [add_sub_add_right_eq_sub, ← map_sub]; exact Hom.mem _ _ _ h
    ((M.twist a).restrict_act _ _ φ.mem h =≫ _).trans <| (M.act_comp (m a) _ z).trans <| (congrArg _ (hφ z y)).trans <|
      (M.act_comp' (m b) _ z).symm.trans (congrArg _ ((M.twist b).restrict_act _ _ φ.mem h).symm)
  naturality _ _ f := GrMod.hom_ext fun _ => (f.comm ..).symm

section
variable {R : Type} [Ring R] [BigLength R] (E : 𝔸.Large R) {g b : G} {d n : ℕ} {c u : Fin d → B} {p : Fin d → ℤ}
  (hp : ∀ k, u k ∈ 𝒜 (-g + p k • 𝔸.h))
include hp

include hφ in
theorem rk_push_mul_le (τ : RankFn (𝔸'.Large R)) {x : Subring.center B} (e : ∑ k, c k • u k = x) :
    τ.rk ((φ.push R).map ((𝔸.mul R x g b).app E)) ≤ ∑ k, τ.rk (𝟙 ((φ.push R).obj ((𝔸.twist R (p k • 𝔸.h)).obj E))) := by
  let j a := (φ.model R).on ((Model.twist a).on E.complexIso)
  let K a := ((φ.res R).mapHomologicalComplex _).obj ((twistComplex 𝒜 R a).obj E.cx)
  let m z a b : K a ⟶ K b := ((𝔸.resMul φ hφ R z a b).mapHomologicalComplex _).app E.cx
  have s z a b := Strict.of (j a) (j b) (m z a b)
  have w (M : GrMod 𝒜 (ModuleCat.{0} R)) a : M.act (a + g) (a + b) x = ∑ k, M.act _ (a + p k • 𝔸.h) (u k) ≫ M.act _ _ (c k) := by
    rw [← e, map_sum]; exact Finset.sum_congr rfl fun k _ => M.act_mul _ _ (hp k) (by abel)
  have v : ((φ.res R).mapHomologicalComplex _).map (((twistMultiplication 𝒜 _ x g b).mapHomologicalComplex _).app E.cx) =
      ∑ k, m (u k) g (p k • 𝔸.h) ≫ m (c k) (p k • 𝔸.h) b := HomologicalComplex.hom_ext _ _ fun t => GrMod.hom_ext fun a => by
    rw [sum_f_app]
    exact (w (E.cx.X t) (φ.deg a)).trans (Finset.sum_congr rfl fun _ _ => rfl)
  have := ((Strict.mul (x := x) (a := g) (b := b) E.complexIso).map (φ.model R)).eq (.sum .univ fun k => (s (u k) g (p k • 𝔸.h)).comp (s (c k) (p k • 𝔸.h) b)) v
  exact (congrArg τ.rk this).trans_le ((τ.sum_le _ _).trans (Finset.sum_le_sum fun k _ => τ.le_mid _ _))

theorem rk_times_push_le (τ : RankFn ((space r).Large R)) {i} (e : ∑ k, c k • u k = 𝔸.x i ^ n) :
    τ.rk (times ((𝔸.toSpace.push R).obj ((𝔸.twist R g).obj E)) ((space r).cen i ^ n) (n • (space r).h)) ≤
      ∑ k, τ.rk (𝟙 (((space r).twist R (p k)).obj ((𝔸.toSpace.push R).obj E))) := by
  rw [times, ← 𝔸.toSpace.push_toTwist R (b := n • 𝔸.h) (x := (space r).cen i ^ n) (y := 𝔸.cen i ^ n) (by simp) (((space r).form i).pow_mem n rfl)
    ((𝔸.toSpace.ring.map_pow ((space r).x i) n).trans (by rw [Hom.ring_x]; rfl)), τ.comp_iso,
    ← τ.comp_iso _ ((𝔸.toSpace.push R).map ((𝔸.twistAdd R g (n • 𝔸.h) _ rfl).hom.app E)), ← Functor.map_comp, toTwist_twist]
  exact (𝔸.rk_push_mul_le 𝔸.toSpace (fun z _ => Subring.mem_center_iff.1 (Subtype.prop _) z) E hp τ (x := 𝔸.cen i ^ n) e).trans
    (Finset.sum_le_sum fun k _ => (τ.congr_id ((𝔸.toSpace.pushTwist R (p k) (p k • 𝔸.h) rfl).app E)).le)
end

theorem exists_twist_induction (g : G) : ∃ M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (ε : ℤˣ) (P : (space r).Large R → Prop),
    (∀ A B C, IsExt A B C → P A → P C → P B) → (∀ A B, Retract A B → P B → P A) → (∀ A, P A → P (A⟦(ε : ℤ)⟧)) →
    (∀ n : ℤ, |n| ≤ M → P (((space r).twist R n).obj ((𝔸.toSpace.push R).obj E))) → P ((𝔸.toSpace.push R).obj ((𝔸.twist R g).obj E)) := by
  choose N hN using 𝔸.strong (-g)
  obtain ⟨n, l⟩ := Finite.exists_le N
  choose d c u e using fun i => Submodule.mem_span_set'.1 (Ideal.pow_mem_of_pow_mem _ (hN i) (l i))
  choose p hp using fun i k => Set.mem_iUnion.1 (u i k).2
  obtain ⟨M', l⟩ := Finite.exists_le fun s : Σ i, Fin (d i) => (p s.1 s.2).natAbs
  obtain ⟨C, M, h⟩ := (space r).exists_rk_le n
  refine ⟨M + M', fun R _ _ E ε P ext ret sh z => ?_⟩
  let ρ := RankFn.factors ext (z 0 (by simp; omega))
  suffices ρ.rk (𝟙 ((𝔸.toSpace.push R).obj ((𝔸.twist R g).obj E))) ≤ C * 0 by
    obtain ⟨S, a, b, p, e⟩ : Factors P (𝟙 ((𝔸.toSpace.push R).obj ((𝔸.twist R g).obj E))) := by simpa [ρ] using this
    exact ret _ _ ⟨a, b, e⟩ p
  refine h R (fun _ => ρ) ε (fun _ _ _ f => ?_) _ _ fun i => spread_le.2 fun _ m _ _ => ?_
  · have : Factors P f → Factors P (f⟦(ε : ℤ)⟧') := fun ⟨S, a, b, p, e⟩ => ⟨_, _, _, sh S p, e ▸ (Functor.map_comp ..).symm⟩
    by_cases k : Factors P f <;> simp [ρ, k, this]
  let τ := ρ.comap ((space r).twist R (m • (space r).h)) (·.map _)
  refine (𝔸.rk_times_push_le E (hp i) τ (e i)).trans (Finset.sum_nonpos fun k _ => (ite_eq_left ?_).le)
  have v := ((space r).twistAdd R (p i k) (m • (space r).h) (p i k + m) (by simp)).app ((𝔸.toSpace.push R).obj E)
  exact ⟨_, v.hom, v.inv, z _ (by have := l ⟨i, k⟩; grind), v.hom_inv_id.trans (((space r).twist R (m • (space r).h)).map_id _).symm⟩

theorem exists_built (g : G) : ∃ M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R),
    Built (fun F => ∃ n : ℤ, |n| ≤ M ∧ F = ((space r).twist R n).obj ((𝔸.toSpace.push R).obj E)) ((𝔸.toSpace.push R).obj ((𝔸.twist R g).obj E)) :=
  (𝔸.exists_twist_induction g).imp fun _ h R _ _ E =>
    h R E 1 _ (fun _ _ _ => .ext) (fun _ _ => .retract) (fun _ => .shift) fun n l => .of ⟨n, l, rfl⟩

end RamanujanBound.Axes
