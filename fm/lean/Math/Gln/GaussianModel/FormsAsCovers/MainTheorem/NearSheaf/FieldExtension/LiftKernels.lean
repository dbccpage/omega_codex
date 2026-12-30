import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.WildLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.MatrixModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.LargerField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.ProportionalRank

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory Limits RamanujanBound GaussianFoundations.Laurent QuaternionForms Matrix FormsAsCovers.Hall
open Grand (FineAxes)
open Grand.Lift (Carrier Values Stable)
open FormsAsCovers.Near.Lift (Frame DeformedStability)
open GaussianFoundations.TestsBoundedBy (odd)

variable {G B S K R A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  [FineAxes 𝔸] [OpField K] [Ring R] [Algebra ℚ R] [BigLength R] [Ring A] {𝔽 : Frame A 𝔸} {s : Scale r} {ν}

theorem rank_comp_action {C : Type*} [Category C] [Abelian C] [SemiLength C] {M N : C} (f : M ⟶ N) (φ : K →+* End N) (comm : ∀ x, ∃ v, f ≫ act φ x = v ≫ f) (u) :
    RamanujanBound.rank (f ≫ act φ u) = ‖u‖ * RamanujanBound.rank f := by
  have ex (x) : ∃ k, k ≫ Abelian.image.ι f = Abelian.image.ι f ≫ act φ x := ⟨_, kernel.lift_ι _ _ <| by
    obtain ⟨v, e⟩ := comm x
    rw [← cancel_epi (Abelian.factorThruImage _), ← Category.assoc, ← Category.assoc, Abelian.image.fac, e, Category.assoc, cokernel.condition, comp_zero, comp_zero]⟩
  choose k e using ex
  have one : k 1 = 𝟙 _ := (cancel_mono _).1 ((e 1).trans (by simp))
  have mul (x y) : k (x * y) = k y ≫ k x := (cancel_mono _).1 ((e _).trans (by rw [Category.assoc, e, ← Category.assoc, e, Category.assoc, act_comp]))
  have add (x y) : k (x + y) = k x + k y := (cancel_mono _).1 ((e _).trans (by rw [map_add, Preadditive.comp_add, Preadditive.add_comp, e, e]))
  conv_lhs => rw [← Abelian.image.fac f, Category.assoc, rank_epi_comp, ← e, rank_comp_mono]
  exact (rank_action (R := K) (.mk' (β := End _) (.mk (N := End _) (.mk (N := End _) k one) mul) add) u).trans (by rw [len_abelianImage, mul_comm])

theorem rank_corner_eq_norm_mul_rank {D : DeformedStability 𝔽 R s ν} {M N M' N' : Nice D} (f : M ⟶ N) (g : M' ⟶ N') (w : K → (N.obj ⟶ N.obj)) (one : w 1 = 𝟙 _) (add : ∀ x y, w (x + y) = w x + w y)
    (mul : ∀ x y, w (x * y) = w y ≫ w x) (comm : ∀ x, ∃ v, f.hom ≫ w x = v ≫ f.hom) {u} (i p i' p') (a : i ≫ (f.hom ≫ w u) ≫ p' = g.hom) (b : p ≫ g.hom ≫ i' = f.hom ≫ w u) :
    hrk g = ‖u‖ * hrk f := by
  have le {M N M' N' : Nice D} {f : M ⟶ N} {g : M' ⟶ N'} {i p} (e : i ≫ f.hom ≫ p = g.hom) : hrk g ≤ hrk f := by
    rw [← show ObjectProperty.homMk i ≫ f ≫ ObjectProperty.homMk p = g from ObjectProperty.hom_ext _ e, hrk, Functor.map_comp, Functor.map_comp]; exact rank_comp_comp_le ..
  rw [(le (f := f ≫ ObjectProperty.homMk (Y := N) (w u)) a).antisymm (le b), hrk, Functor.map_comp]
  let φ : K →+* End ((heart D).obj N) := (RingHom.mk' ((heart D).mapEnd N) fun _ _ => (heart D).map_add).comp <| .mk' (β := End N)
    (.mk (N := End N) (.mk (N := End N) (fun x => ObjectProperty.homMk (w x)) (ObjectProperty.hom_ext _ one)) fun _ _ => ObjectProperty.hom_ext _ (mul ..))
    fun _ _ => ObjectProperty.hom_ext _ (add ..)
  refine rank_comp_action _ φ (fun x => ?_) u
  obtain ⟨v, e⟩ := comm x
  have k : f ≫ ObjectProperty.homMk (Y := N) (w x) = ObjectProperty.homMk (X := M) v ≫ f := ObjectProperty.hom_ext _ e
  exact ⟨_, ((heart D).map_comp ..).symm.trans ((congrArg (heart D).map k).trans ((heart D).map_comp ..))⟩

namespace Rows

variable {E F : Rows K 𝒜} {M M' : Carrier K R} {t : ℝ}

theorem commute_spare {x y : K} (a : Lies usedᶜ x) (b : Lies used y) : Commute x y := (a.apart b disjoint_compl_left).commute

abbrev ActionLiesOn.const (h : E.ActionLiesOn used) (M : Carrier K R) {x : K} (o : Lies usedᶜ x) := h.map (M := M) (M' := M) (M.φ x) fun l v => congr($((commute_spare o l).map M.φ) v)

theorem rank_of_corner {D : DeformedStability 𝔽 R s ν} (C : Corner M M' t) (a : E.ActionLiesOn used) (b : F.ActionLiesOn used) {f : Hom E F} (o : f.EntriesLieOn used) (p q p' q') :
    hrk (D := D) (M := ⟨_, p'⟩) (N := ⟨_, q'⟩) (ObjectProperty.homMk (f.wild M')) = t * hrk (D := D) (M := ⟨_, p⟩) (N := ⟨_, q⟩) (ObjectProperty.homMk (f.wild M)) := by
  have pc {x} (o : Lies used x) v : C.p (M.φ x v) = M'.φ x (C.p v) :=
    Function.LeftInverse.injective C.p_i (by rw [C.comm o, C.i_p, C.i_p]; exact congr($((commute_spare (C.lies C.u) o).map M.φ) v))
  refine (rank_corner_eq_norm_mul_rank _ _ (fun x => ActionLiesOn.const b M (C.lies x)) (hom_ext fun _ v => funext fun i => by exact congr($((M.φ.comp C.m).map_one) (v.1 i)))
    (fun x y => hom_ext fun _ v => funext fun i => by exact congr($((M.φ.comp C.m).map_add x y) (v.1 i)))
    (fun x y => hom_ext fun _ v => funext fun i => by exact congr($((M.φ.comp C.m).map_mul x y) (v.1 i)))
    (fun _ => ⟨_, a.natural b o ..⟩) (u := C.u) (a.map C.i C.comm) (a.map C.p pc) (b.map C.i C.comm) (b.map C.p pc) (hom_ext fun g v => funext fun i => ?_) ?_).trans (congrArg (· * _) C.norm)
  · change C.p (M.φ _ (mat M.φ _ (C.i ∘ v.1) i)) = _
    rw [← mat_comm C.i fun i j => C.comm (o g i j), ← C.i_p, C.p_i]; exact C.p_i _
  change a.map C.p pc ≫ f.wild M' ≫ _ = _
  rw [← Category.assoc, ← a.natural b o]; exact hom_ext fun _ _ => funext fun _ => C.i_p _

variable (𝔸 s)

abbrev WindowRowIndex (E : Rows K 𝒜) := Σ n : Window s, E.ι (n.1 • 𝔸.h)

def Hom.win (f : Hom E F) : Matrix (F.WindowRowIndex 𝔸 s) (E.WindowRowIndex 𝔸 s) K := blockDiagonal' fun _ => f.app _

variable {𝔸 s}

@[simp] theorem window_mul_id (f : Hom E F) : f.win 𝔸 s * (Hom.id E).win 𝔸 s = f.win 𝔸 s := by simp [Hom.win, ← blockDiagonal'_mul, f.one]

@[simp] theorem id_mul_window (f : Hom E F) : (Hom.id F).win 𝔸 s * f.win 𝔸 s = f.win 𝔸 s := by simp [Hom.win, ← blockDiagonal'_mul, ← f.comm (one_mem _), f.one]

theorem mat_window_apply (φ : K →+* Module.End R M.V) (f : Hom E F) (v n i) : mat φ (f.win 𝔸 s) v ⟨n, i⟩ = mat φ (f.app _) (v ⟨n, ·⟩) i := by
  rw [mat_apply, mat_apply, Fintype.sum_sigma, Fintype.sum_eq_single n fun k z => by simp [Hom.win, blockDiagonal'_apply_ne _ _ _ z.symm]]; simp [Hom.win]

theorem Hom.EntriesLieOn.win {f : Hom E F} {U} (h : f.EntriesLieOn U) (i j) : Lies U (f.win 𝔸 s i j) := by rw [Hom.win, blockDiagonal'_apply]; split; exacts [h .., lies_zero]

theorem lies_mul' {α β γ : Type} [Fintype β] {U} {x : Matrix α β K} {y : Matrix β γ K} (a : ∀ i j, Lies U (x i j)) (b : ∀ i j, Lies U (y i j)) (i j) : Lies U ((x * y) i j) :=
  Finset.sum_induction _ (Lies U) (fun _ _ => lies_add) lies_zero fun _ _ => lies_mul (a ..) (b ..)

variable (𝔸 s E) in
structure Pack where
  π : Matrix Unit (E.WindowRowIndex 𝔸 s) K
  σ : Matrix (E.WindowRowIndex 𝔸 s) Unit K
  odd (i j) : Lies (.range odd) (π i j) ∧ Lies (.range odd) (σ j i)
  eq : (Hom.id E).win 𝔸 s * σ * π = (Hom.id E).win 𝔸 s

namespace Pack

variable (P : E.Pack 𝔸 s) (Q : F.Pack 𝔸 s) (f : Hom E F)

def op : K := (Q.π * f.win 𝔸 s * P.σ) () ()

theorem mul_π : Q.π * f.win 𝔸 s * P.σ * P.π = Q.π * f.win 𝔸 s := by simpa [← Matrix.mul_assoc, Matrix.mul_assoc Q.π _ ((Hom.id E).win 𝔸 s)] using congrArg (Q.π * f.win 𝔸 s * ·) P.eq

theorem id_op : Q.op Q (.id F) * P.op Q f = P.op Q f := by
  have : Q.π * (Hom.id F).win 𝔸 s * Q.σ * (Q.π * f.win 𝔸 s * P.σ) = Q.π * f.win 𝔸 s * P.σ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_π, Matrix.mul_assoc Q.π, id_mul_window]
  rw [op.eq_1 P, ← congrFun₂ this () (), mul_apply (M := _ * Q.σ), Fintype.sum_unique]
  exact congrArg _ (by simpa only [mul_apply (M := _ * Q.σ), Fintype.sum_unique] using congrFun₂ this () ())

theorem op_apply (φ : K →+* Module.End R M.V) (v : Unit → M.V) : φ (P.op Q f) (v ()) = mat φ (Q.π * f.win 𝔸 s * P.σ) v () := by rw [mat_apply, Fintype.sum_unique]; rfl

variable (M) in
def emb : (∀ n : Window s, (E.wild M).obj (n.1 • 𝔸.h)) →ₗ[R] M.V := .proj () ∘ₗ mat M.φ P.π ∘ₗ ⟨⟨fun v i => (v i.1).1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem injective : Function.Injective (P.emb M) := fun v w e => funext fun n => Subtype.ext <| funext fun i => by
  have k (v) : mat M.φ ((Hom.id E).win 𝔸 s * P.σ) (fun _ => P.emb M v) ⟨n, i⟩ = (v n).1 i :=
    (congrFun (mat_mat M.φ _ P.π _) _).trans (by rw [P.eq, mat_window_apply]; exact congrFun (mat_one (v n)) i)
  rw [← k, e, k]

theorem op_emb (φ : K →+* Module.End R M.V) (h) (same : ∀ x, Lies (.range GaussianFoundations.TestsBoundedBy.odd) x → φ x = M.φ x) (v) :
    φ (P.op Q f) (P.emb M v) = Q.emb M fun n => (f.with φ h).app _ (v n) := by
  have e {E : Rows K 𝒜} (P : E.Pack 𝔸 s) (v) : P.emb M v = mat φ P.π (fun i => (v i.1).1 i.2) () :=
    (mat_apply M.φ P.π ..).trans (by simp only [mat_apply, same _ (P.odd ..).1]; rfl)
  rw [e, e, op_apply, mat_mat, mul_π, ← mat_mat]; exact congrArg (mat φ _ · ()) (funext fun _ => mat_window_apply ..)

theorem emb_map (o : E.ActionLiesOn .univ) (u : M'.V →ₗ[R] M.V) (c) (v) : u (P.emb M' v) = P.emb M fun n => (o.map u c).app _ (v n) :=
  congrFun (mat_comm u (fun _ _ => c (Nominal.lies _)) _) ()

theorem range_emb : (Q.emb M ∘ₗ .piMap fun n : Window s => ((f.wild M).app (n.1 • 𝔸.h)).hom).range = (M.φ (P.op Q f)).range := by
  refine le_antisymm (fun _ ⟨v, e⟩ => ⟨_, (P.op_emb Q f M.φ (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) v).trans e⟩) ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨fun n => ⟨_, fun i => mat M.φ P.σ (fun _ => v) ⟨n, i⟩, rfl⟩, .trans ?_ (P.op_apply Q f M.φ fun _ => v).symm⟩
  rw [← mat_mat, ← mat_mat]; exact congrArg (mat M.φ Q.π · ()) (funext fun ⟨n, i⟩ => (congrFun (mat_mat ..) i).trans (by rw [f.one, mat_window_apply]))

end Pack

variable (deform : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s ν)

variable (E) in
def Lifts (z : ℝ) : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (M : Carrier K R),
  ∃ nice, len ((heart (deform R)).obj ⟨E.wild M, nice⟩) = (moduleLength R M.V).toReal * z

variable {deform} {z z' : ℝ}

abbrev Lifts.obj (h : E.Lifts deform z) (M : Carrier K R) : Nice (deform R) := ⟨E.wild M, (h R M).1⟩

abbrev Lifts.hom (h : E.Lifts deform z) (k : F.Lifts deform z') (f : Hom E F) (M : Carrier K R) : h.obj M ⟶ k.obj M := ObjectProperty.homMk (f.wild M)

end Rows

open Rows

variable {deform : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s ν} {J : Type} {E : J → Rows K 𝒜} {z : J → ℝ}

variable (E) in
structure Arrow (U : Set GaussianFoundations.Site) where
  (src tgt : J)
  f : Hom (E src) (E tgt)
  on : f.EntriesLieOn U

variable (P : ∀ j, (E j).Pack 𝔸 s) (h : ∀ j, (E j).Lifts deform (z j)) (o : ∀ j, (E j).ActionLiesOn (.range odd ∩ used))

variable (z) in
abbrev wish (ρ : Arrow E (.range odd ∩ used) → ℝ) : Wish K where
  J := J
  I := Arrow E (.range odd ∩ used)
  z j := ‖(P j).op (P j) (.id _)‖ - share s * z j
  Maps y j k := ∃ f, (P j).op (P k) f = y
  y a := (P _).op (P _) a.f
  target := Arrow.tgt
  s a := ‖(P a.tgt).op (P _) (.id _)‖ - share s * z a.tgt + share s * ρ a
  lies a := lies_mul' (lies_mul' (fun _ _ => ((P _).odd ..).1) fun _ _ => (a.on.win ..).mono inf_le_left) (fun _ _ => ((P _).odd ..).2) ..

include o in
set_option maxHeartbeats 800000 in
theorem nonempty_proportionalSubspaces {ρ} (W : Values) (ψ : K →+* W.End) (𝒳 : Set W.Sub) (all : Gives (fun _ _ _ _ M (a : Arrow E _) => hrk ((h _).hom (h _) a.f M)) ρ (carrier W ψ))
    (each : ∀ X : 𝒳, ∃ st : Stable (.range ψ) X.1, Gives (fun _ _ _ _ M (a : Arrow E _) => hrk ((h _).hom (h _) a.f M)) ρ ((carrier W ψ).sub st) ∧
      Gives (fun _ _ _ _ M (a : Arrow E _) => hrk ((h _).hom (h _) a.f M)) ρ ((carrier W ψ).quot st)) : Nonempty ((wish z P ρ).ProportionalSubspaces W ψ 𝒳) := by
  choose st sub quot using each
  let M := carrier W ψ
  have any (j) : (E j).ActionLiesOn .univ := fun _ _ _ _ _ _ => Nominal.lies _
  let i (j X) : (h j).obj (M.sub (st X)) ⟶ (h j).obj M := ObjectProperty.homMk ((any j).map X.1.subtype fun _ _ => rfl)
  let q (j X) : (h j).obj M ⟶ (h j).obj (M.quot (st X)) := ObjectProperty.homMk ((any j).map X.1.mkQ fun _ _ => rfl)
  have inj (j X a) : Function.Injective ((i j X).hom.app a) := fun _ _ e => Subtype.ext (funext fun k => Subtype.ext congr($e.1 k))
  have onto (j X) := rank_eq_len_of_surjective (q j X) fun a ⟨_, v, e⟩ => by
    obtain ⟨v, rfl⟩ := X.1.mkQ_surjective.comp_left v
    exact ⟨⟨_, v, rfl⟩, Subtype.ext ((mat_comm (φ := ψ) (φ' := (M.quot (st X)).φ) X.1.mkQ (fun _ _ _ => rfl) v).trans e)⟩
  obtain ⟨g, Z, le, key⟩ := exists_wild (Sum.elim (fun j => (h j).obj M) fun x : J × J × 𝒳 => (h x.1).obj M ⊞ (h x.2.1).obj (M.sub (st x.2.2)))
    (Sum.rec (fun j => (P j).emb M) fun _ => 0)
  have range (j) : ((P j).emb M).range = (ψ ((P j).op (P j) (.id _))).range := by
    refine .trans (congrArg LinearMap.range (LinearMap.ext fun v => ?_)) ((P j).range_emb (M := M) (P j) (.id _))
    rw [LinearMap.comp_apply]; congr 1; exact funext fun n => Subtype.ext (mat_one (v n)).symm
  have size (N : Carrier K W.R) (x) : (moduleLength W.R (N.φ x).range).toReal = ‖x‖ * (moduleLength W.R N.V).toReal := by
    simpa using congrArg ENNReal.toReal (Grand.Lift.gauge_range (Grand.ParametrisedFamilies.gauge W.R) (by simpa using N.fin) N.φ x)
  have image (X x) : ((M.sub (st X)).φ x).range.map X.1.subtype = X.1.map (ψ x) := by rw [← LinearMap.range_comp, ← LinearMap.range_domRestrict]; rfl
  let im {N k} (f : N ⟶ (h k).obj M) := ((P k).emb M ∘ₗ ((rows _).map f).hom.hom).range
  have part {j k} (f : Hom (E j) (E k)) (X) : im ((h j).hom (h k) f _ ≫ i k X) = X.1.map (ψ ((P j).op (P k) f)) := by
    rw [← image, ← Pack.range_emb, ← LinearMap.range_comp]; refine congrArg LinearMap.range (LinearMap.ext fun v => ?_)
    exact (((P k).emb_map (M := M) (M' := M.sub (st X)) (any k) X.1.subtype (fun _ _ => rfl) fun n => (f.wild _).app _ (v n)).symm)
  have desc {N N' k} (f : N ⟶ (h k).obj M) (f' : N' ⟶ _) : im (biprod.desc f f') = im f ⊔ im f' := by
    have l {N N'} (u : N' ⟶ N) (f : N ⟶ (h k).obj M) : im (u ≫ f) ≤ im f := fun _ ⟨v, e⟩ => ⟨((rows _).map u).hom v, e⟩
    refine (sup_le (by simpa using l biprod.inl (biprod.desc f f')) (by simpa using l biprod.inr (biprod.desc f f'))).antisymm' ?_
    rw [biprod.desc_eq]; rintro _ ⟨v, rfl⟩; exact Submodule.mem_sup.2 ⟨_, l biprod.fst f ⟨v, rfl⟩, _, l biprod.snd f' ⟨v, rfl⟩, (map_add ((P k).emb M) ..).symm⟩
  have len (x k) (f) : (moduleLength g.next.R ↥(Z (.inl k) ⊔ g.sub (im (k := k) f))).toReal = (wish z P ρ).z k * (moduleLength W.R W.V).toReal + share s * hrk f :=
    ((key x (.inl k) f).2 (P k).injective).trans <| congrArg (· + _) <| .trans (congr($((congrArg ENNReal.toReal (moduleLength_congr (LinearEquiv.ofInjective _ ((P k).injective (M := M))))).trans
      (range k ▸ size M _)) - share s * $((h k W.R M).2))) (by ring)
  have base (k) : (moduleLength g.next.R (Z (.inl k))).toReal = (wish z P ρ).z k * (moduleLength W.R W.V).toReal := by
    have := len (.inl k) k 0
    rwa [show im 0 = ⊥ from (congrArg _ (LinearMap.comp_zero _)).trans LinearMap.range_zero, map_bot, sup_bot_eq, hrk, Functor.map_zero, RamanujanBound.rank_zero, mul_zero, add_zero] at this
  have sum (a : Arrow E _) (X : 𝒳) : g.next.rel ((g.sub (ψ ((P _).op (P _) a.f)).range ⊔ Z (.inl a.tgt)) ⊓ g.sub X) = (wish z P ρ).s a * W.rel X := by
    let e := (P a.tgt).op (P _) (.id _)
    have one : (h a.tgt).hom (h _) (.id _) _ ≫ i _ X = i _ X := ObjectProperty.hom_ext _ (hom_ext fun _ v => congrArg (Subtype.val ∘ ·) (mat_one v))
    have x := len (.inr (a.src, a.tgt, X)) a.tgt (biprod.desc ((h _).hom (h _) a.f M) (i _ X))
    have y := len (.inl a.src) a.tgt ((h _).hom (h _) a.f M)
    have whole : im ((h _).hom (h _) a.f M) = _ := (P a.src).range_emb (M := M) (P _) a.f
    have parts : (moduleLength W.R W.V).toReal = (moduleLength W.R X).toReal + (moduleLength W.R (W.V ⧸ X.1)).toReal := by
      rw [← ENNReal.toReal_add (W.fin_sub _) (M.quot (st X)).fin]; exact congrArg _ (moduleLength_eq_add_quotient X.1)
    have push : hrk ((h _).hom (h _) a.f M ≫ q _ X) = hrk ((h _).hom (h _) a.f (M.quot (st X))) := by
      rw [show (h _).hom (h _) a.f M ≫ q _ X = q _ X ≫ (h _).hom (h _) a.f _ from
        ObjectProperty.hom_ext _ ((any _).natural (M := M) (M' := M.quot (st X)) (any _) (f := a.f) (fun _ _ _ => Nominal.lies _) X.1.mkQ fun _ _ => rfl), hrk, Functor.map_comp]
      exact (rank_comp_le_right ..).antisymm (by linarith [rank_sylvester ((heart _).map (q _ X)) ((heart _).map ((h _).hom (h _) a.f _)), onto a.src X])
    rw [rank_biprod_desc₂ (q := q _ X) (inj _ X) (ObjectProperty.hom_ext _ (hom_ext fun _ v => funext fun k => (Submodule.Quotient.mk_eq_zero _).2 (v.1 k).2))
      (by rw [onto, (h ..).2, (h ..).2, (h ..).2, ← add_mul, ← parts]), push, (h ..).2, show hrk _ = _ from quot X a, desc, ← one, part, whole, map_sup, ← sup_assoc] at x
    rw [whole, show hrk _ = _ from all a] at y
    have meet : (ψ e).range ⊓ X = X.1.map (ψ e) := (le_inf LinearMap.map_le_range (Submodule.map_le_iff_le_comap.2 (st X _ ⟨e, rfl⟩))).antisymm' fun v ⟨⟨w, k⟩, m⟩ =>
      ⟨v, m, by rw [← k, ← Module.End.mul_apply, ← map_mul, Pack.id_op]⟩
    have low : Z (.inl a.tgt) ⊔ g.sub (ψ ((P _).op (P _) a.f)).range ≤ g.sub (ψ e).range := sup_le (range a.tgt ▸ le (.inl _))
      (OrderHomClass.mono g.sub (by rw [← Pack.id_op, map_mul]; exact LinearMap.range_comp_le_range ..))
    have := g.next.rel_sup_add_inf (Z (.inl a.tgt) ⊔ g.sub (ψ ((P _).op (P _) a.f)).range) (g.sub (X.1.map (ψ e)))
    rw [sup_comm, ← inf_of_le_left low, inf_assoc, ← map_inf, meet, eq_sub_of_add_eq' this]
    simp only [Values.rel, g.len_top]
    rw [x, y, g.len, ← image, ← moduleLength_congr (Submodule.equivSubtypeMap X.1 _), size (M.sub (st X)), eq_sub_of_add_eq' parts.symm]
    ring
  refine ⟨g, (Z <| .inl ·), fun j f c => (key (.inl j) (.inl j) (ObjectProperty.homMk ((any j).map (M := M) (M' := M) f fun {x} _ v => congr($(c x) v).symm))).1 f
    (LinearMap.ext ((P j).emb_map (M := M) (M' := M) (any j) f fun {x} _ v => congr($(c x) v).symm)), ?_, fun j X m => ?_, fun a X m => sum a ⟨X, m⟩, fun a X m => ?_⟩
  · rintro φ _ j k same ⟨f, rfl⟩
    have e (j) {a b x} (m : x ∈ 𝒜 (b - a)) : mat ψ ((E j).act a b x) = mat φ ((E j).act a b x) :=
      LinearMap.ext fun v => funext fun _ => by simp only [mat_apply, same _ ((o j m ..).mono inf_le_left)]
    exact (key (.inl j) (.inl k) (ObjectProperty.homMk (f.with (M := M) φ fun _ _ _ m => ⟨e j m, e k m⟩))).1 _ (LinearMap.ext ((P j).op_emb (M := M) (P k) f φ
      (fun _ _ _ m => ⟨e j m, e k m⟩) same))
  · have zero := all ⟨j, j, .zero .., fun _ _ _ => lies_zero⟩
    dsimp only at zero
    rw [show (h j).hom (h j) (.zero ..) M = 0 from ObjectProperty.hom_ext _ (hom_ext fun _ v => congr($((mat ψ).map_zero) v.1)), hrk, Functor.map_zero, RamanujanBound.rank_zero] at zero
    simpa [(mul_eq_zero.1 zero.symm).resolve_left W.pos.ne', show (P j).op (P j) (.zero ..) = 0 by simp [Pack.op, Hom.win, ← Pi.zero_def]]
      using sum ⟨j, j, .zero .., fun _ _ _ => lies_zero⟩ ⟨X, m⟩
  have x := len (.inr (a.src, a.src, ⟨X, m⟩)) a.tgt (biprod.desc 0 ((h _).hom (h _) a.f _ ≫ i _ ⟨X, m⟩))
  have keep : hrk (biprod.desc (0 : (h a.src).obj M ⟶ _) ((h _).hom (h _) a.f _ ≫ i _ ⟨X, m⟩)) = hrk ((h _).hom (h _) a.f (M.sub (st ⟨X, m⟩))) := by
    rw [biprod.desc_eq, comp_zero, zero_add, hrk, Functor.map_comp, rank_epi_comp, Functor.map_comp]
    exact (rank_comp_le_left ..).antisymm (by linarith [rank_sylvester ((heart _).map ((h _).hom (h _) a.f _)) ((heart _).map (i _ ⟨X, m⟩)), rank_eq_len_of_injective _ (inj a.tgt ⟨X, m⟩)])
  rw [desc, part, show im 0 = ⊥ from (congrArg _ (LinearMap.comp_zero _)).trans LinearMap.range_zero, bot_sup_eq] at x
  simp only [Values.rel, g.len_top]
  rw [x.trans (congrArg (_ + _ * ·) (keep.trans (sub _ a))), base]; ring

end FormsAsCovers.Summit.Near.Copy
