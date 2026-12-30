import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.UltrapowerPowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePowerClasses
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Volumes

noncomputable section
namespace FormsAsCovers.Summit.Square
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter FormsAsCovers.Powers FormsAsCovers.Period GaussianTensorProducts.Product.Transfer Finset
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late)
open FormsAsCovers.Graph (base)
open Over (Wide)
open scoped Grand.Volume Pointwise

section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Volume.Exact k₀] [Volume.Exact k]
  {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {φ₀ : Powers.Flow k₀} {φ : Powers.Flow k} {g : J' → J}
  {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₀} {𝓚 : Compositum 𝓕 φ} {R₀ : ∀ b, (𝓕 (g b)).Ruler} {R : ∀ j, (𝓕 j).Ruler} (K : Link g 𝓑 𝓚)
  (𝓢₀ : 𝓑.smallness.Stable late (𝓑.ruler R₀)) (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))

omit [Fintype J] in
theorem expMap_single (b) (ψ : (𝓕 (g b)).E) : expMap 𝓕 g (Pi.single b ψ) = Pi.single (g b) ψ := (Fintype.sum_eq_single b (by simp +contextual)).trans (by simp)

theorem covers_link (flow : ∀ t > 0, ∀ A : F.Sub Unit, K.σ (φ₀.emb t A) = φ.emb t (K.σ A)) {a N : ℕ}
    (e₀ : 𝓢₀.D = a) (e : 𝓢.D = N) (pos : 0 < a) (le : a ≤ N) : Covers (𝓚.numbers 𝓢 e) (𝓑.numbers 𝓢₀ e₀) (expMap 𝓕 g) :=
  ⟨pos, le, ⟨_, free_of (.sum fun j _ => isPolytope_lift (R₀ j).polytope), (div_pos_iff_of_pos_right (by positivity)).1 (one_pos.trans_eq (𝓑.vol_ruler 𝓢₀ e₀).symm)⟩,
    K.isRuzsa 𝓢₀ 𝓢 flow e₀ e⟩

omit [DecidableEq J] [DecidableEq J'] in
theorem small_link : Tendsto (Cover.Model.image K.σ) 𝓢₀.counter.small 𝓢.counter.small :=
  𝓢.small_of_tiny (mem_inf_of_left fun Z (o : 1 ≤ Z) n => one_subset.2 (mem_image.2 ⟨1, one_subset.1 (o n), map_one _⟩)) fun δ p =>
    let ⟨_, q, h⟩ := exists_tinySet_map 𝓕 g p
    (𝓢₀.eventually_tiny (𝓑.isRow R₀) q).mono fun _ t => t.mono fun _ t => by simpa [Cover.Model.image] using h K t

omit [DecidableEq J'] in
theorem mono_link {ψ a} (x : (𝓑.monos 𝓢₀).Mono ψ a) : (𝓚.monos 𝓢).Mono (expMap 𝓕 g ψ) (OpHom.ofFEmb K.σ ∘ a) := by
  let f : (ℕ → ℕ → Op F) →* ℕ → ℕ → Op Ω := ((OpHom.ofFEmb K.σ).toRingHom.toMonoidHom.compLeft ℕ).compLeft ℕ
  have val (a m n) : f a m n = OpHom.ofFEmb K.σ (a m n) := rfl
  have same {a b} : Vol.Same 𝓢₀.counter a b → Vol.Same 𝓢.counter (f a) (f b) := by
    rintro ⟨d, ⟨unit, small⟩, rfl⟩
    exact ⟨f d, ⟨unit.map f, ((small_link K 𝓢₀ 𝓢).comp small).congr fun m => funext fun n => by simp [Cover.Model.image, Volume.single, val, ← singleton_one]⟩, (map_mul ..).symm⟩
  refine Vol.Agree.trans ⟨⟨x.central.unit.map f, fun g => ?_⟩, same x.same, same x.left, same x.right⟩ (K.mono_unit 𝓢 ψ)
  convert same (x.central.copy g) using 1
  exacts [funext₂ fun m n => (map_smul (OpHom.ofFEmb K.σ) ..).symm, rfl]

end

variable {L : Lin} [World L] [Arith L] {n u v N : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  {T : Total.Core 𝓖 𝓗 S}

variable (T) in
structure _root_.FormsAsCovers.Summit.Total.Core.IsFull : Prop where
  ground : T.ground.IsFull
  left : 𝓖.SeesLegs
  right : 𝓗.SeesLegs

abbrev Index (u : ℕ) := Σ b : Option Bool, b = some true → Fin (u + 1)

def Index.copy (j : Index u) : Fin (u + 1) := if h : j.1 = some true then j.2 h else 0

abbrev Index.at' (i : Fin (u + 1)) (b : Option Bool) : Index u := ⟨b, fun _ => i⟩

theorem Index.at_copy (j : Index u) : .at' j.copy j.1 = j := congrArg (Sigma.mk j.1) (funext fun h => by simp [copy, h])

theorem Index.exists_eq (j : Index u) : ∃ i b, .at' i b = j := ⟨_, _, j.at_copy⟩

variable (𝓖 𝓗 S)

abbrev kinds (u : ℕ) (j : Index u) : Factor := Over.factors 𝓖 𝓗 S.factor j.1

def expo (i : Fin (u + 1)) : Total.Exponents 𝓖 𝓗 S →+ ∀ j, (kinds 𝓖 𝓗 S u j).E := expMap (kinds 𝓖 𝓗 S u) (.at' i)

abbrev units (i : Fin (u + 1)) := (expo 𝓖 𝓗 S i).comp (Total.exponent 𝓖 𝓗 S)

variable (n) in
def basic : Exponent (base n) × (ℕ →₀ ℝ) →+ Wide n := .prodMap (.inr ..) (.id _)

variable {𝓖 𝓗 S}

theorem copyExponentMap_single (i : Fin (u + 1)) (b ψ) : expo 𝓖 𝓗 S i (Pi.single b ψ) = Pi.single (M := fun j => (kinds 𝓖 𝓗 S u j).E) (.at' i b) ψ := expMap_single ..

theorem copyExponentMap_injective (i : Fin (u + 1)) : Function.Injective (expo 𝓖 𝓗 S i) := Function.LeftInverse.injective (g := fun ψ b => ψ (.at' i b)) fun ψ => funext fun b => by
  simp only [expo, expMap, AddMonoidHom.mk'_apply, Finset.sum_apply]
  exact (Fintype.sum_eq_single b fun _ k => Pi.single_eq_of_ne' (mt (congrArg Sigma.fst) k) _).trans (Pi.single_eq_same ..)

theorem expo_single_eq_of_ne (i j : Fin (u + 1)) {b} (h : b ≠ some true) (ψ) : expo 𝓖 𝓗 S i (Pi.single b ψ) = expo 𝓖 𝓗 S j (Pi.single b ψ) := by
  rw [copyExponentMap_single, copyExponentMap_single]; exact congrArg (fun c => Pi.single (M := fun j => (kinds 𝓖 𝓗 S u j).E) ⟨b, c⟩ ψ) (funext fun e => (h e).elim)

theorem exponent_basic (φ) : Total.exponent 𝓖 𝓗 S (basic n φ) = Pi.single (some false) (-φ.1) + Pi.single none (-(0, φ.2)) := by
  rw [show basic n φ = ((0, - -φ.1), 0) + (0, φ.2) by simp [basic, Prod.map], map_add, Over.exponents_right, Over.exponents_third]; rfl

theorem units_basic (i j : Fin (u + 1)) : (units 𝓖 𝓗 S i).comp (basic n) = (units 𝓖 𝓗 S j).comp (basic n) := AddMonoidHom.ext fun φ => by
  simp only [AddMonoidHom.comp_apply, exponent_basic, map_add]; rw [expo_single_eq_of_ne i j (by simp), expo_single_eq_of_ne i j (by simp)]

variable (full : T.IsFull)

def part : ∀ b, T.ground.B.Part L (Over.factors 𝓖 𝓗 S.factor b)
  | some true => T.ground.x.part full.left
  | some false => T.ground.y.part full.right
  | none => letI P := T.ground.B.square S.moderate S.two; ⟨P.emb, P.const, P.flow, { P.sharp with }, P.legs.imp fun _ h => ⟨{ h.1 with }, h.2⟩⟩

theorem incl_emb (b) {ι : Type} [Finite ι] (A : Lin.Sub _ ι) : (Cover.Model.host T.ground.x T.ground.y).incl (T.source.𝓚.emb b A) = (part full b).emb A :=
  (Cover.Model.Host.Has.incl_emb ..).trans (by rcases b with _ | _ | _ <;> rfl)

abbrev parts (u) (j : Index u) := pullPart ((copies L T.ground.B u).hom j.copy) (part full j.1)

theorem parts_at (i : Fin (u + 1)) (b) {ι : Type} [Finite ι] (A : Lin.Sub _ ι) :
    (parts full u (.at' i b)).emb A = ((copies L T.ground.B u).hom i).emb L ((part full b).emb A) := by
  rcases b with _ | _ | _
  exacts [emb_same _ _ (Shtuka.Base.square_mem S.moderate S.two A), emb_same _ _ (full.ground.mem A), rfl]

theorem expected (u) : Shtuka.Base.Expected (𝓕 := kinds 𝓖 𝓗 S u) (parts full u) (fun i => ((copies L T.ground.B u).hom i).pull T.ground.x) ((u + 1) * (2 * frank n - 2)) := by
  have := T.rank
  have e : ((u + 1) * (2 * frank n - 2) : ℝ) = ((u + 1) * (2 * frank n - 2) : ℕ) := by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  exact ⟨mul_pos u.succ_pos (by omega), Copies.independent _ full.ground 𝓖 T.rank, fun i V v => ⟨.at' i (some true), V, v, by
    rw [Shtuka.Base.Hom.emb_pull, ← V.sys_source]; simp only [Count.sysMap_sys]; rfl⟩,
    by rw [← e, Fintype.sum_sigma, Fintype.sum_option, Fintype.sum_bool]; simp [kinds, Over.factors, mul_sub, show frank (base n) = 1 from rfl,
      Fintype.card_congr (Equiv.funUnique True (Fin (u + 1)))], .trans (by simp [mul_sub]) e⟩

abbrev source (e : N = 2 + (u + 1) * (2 * frank n - 2)) : Source N where
  Ω := (copies L T.ground.B u).C.Field L
  k := (copies L T.ground.B u).C.consts L
  algebra := Graph.JointVariety.ratAlgebra ((exists_constHom (parts full u (.at' 0 (some true))).const).choose.comp (algebraMap ℚ (Sht.Ground L n)))
  hard := .map (((Shtuka.Kbar L).powConst _).codRestrict ((copies L T.ground.B u).C.consts L) fun _ _ => SitedFieldEmbedding.range_self _).toEmb
  J := Index u
  𝓕 := kinds 𝓖 𝓗 S u
  φ := (copies L T.ground.B u).C.flow L
  𝓚 := Shtuka.Base.total (parts full u)
  R j := T.count.R j.1
  𝓢 := Classical.ofNonempty
  dim := e ▸ (expected full u).dim_total _

def link (i : Fin (u + 1)) : Link (𝓕 := kinds 𝓖 𝓗 S u) (.at' i) T.source.𝓚 (Shtuka.Base.total (parts full u)) :=
  ⟨(((copies L T.ground.B u).hom i).emb L).comp (Cover.Model.host T.ground.x T.ground.y).incl, fun m => emb_mem _ ((Cover.Model.Host.consts_iff _).1 m),
    fun b _ _ A => (congrArg _ (incl_emb full b A)).trans (parts_at full i b A).symm⟩

theorem exists_const (j : Index u) {ι : Type} [Finite ι] (A : Lin.Sub _ ι) (m : (copies L T.ground.B u).C.consts L A) : ∃ B, (kinds 𝓖 𝓗 S u j).k B ∧ (parts full u j).emb B = A := by
  obtain ⟨A, i, rfl⟩ := ((copies L T.ground.B u).hom j.copy).consts A m
  obtain ⟨B, k, rfl⟩ := (Cover.Model.third 𝓖 S.moderate S.imitates T.ground.x S.isUnits S.cauchy).exists_const 𝓗 T.ground.y j.1 A i
  exact ⟨B, k, by rcases j with ⟨_ | _ | _, _⟩ <;> rfl⟩

variable (e : N = 2 + (u + 1) * (2 * frank n - 2))

def hom (i : Fin (u + 1)) : T.source.Hom (source full e) where
  emb := (link full i).σ
  exp := expo 𝓖 𝓗 S i
  injective := copyExponentMap_injective i
  const A := ⟨fun m => let ⟨B, k, e⟩ := exists_const full (.at' i none) A m; ⟨_, T.source.𝓚.const none k, ((link full i).same none B).trans e⟩,
    fun ⟨_, m, e⟩ => e ▸ (link full i).const m⟩
  small := small_link (link full i) T.count.𝓢 _
  mono := mono_link (link full i) T.count.𝓢 _

theorem covers (i : Fin (u + 1)) : Covers (source full e).numbers T.count.all (expo 𝓖 𝓗 S i) :=
  have := T.rank
  covers_link (link full i) T.count.𝓢 _ (fun _ _ _ => (congrArg _ (Cover.Model.Host.incl_scale ..)).trans (emb_flow ..)) _ _ (by omega) (by rw [e, add_one_mul]; omega)

theorem exists_pair_map {M} (e₁ : M = 2 + (1 + 1) * (2 * frank n - 2)) {i j : Fin (u + 1)} (l : i < j) :
    ∃ g, Covers (source full e).numbers (source full e₁).numbers g ∧ ∀ k, g.comp (expo 𝓖 𝓗 S k) = expo 𝓖 𝓗 S (![i, j] k) := by
  obtain ⟨g, eq⟩ := exists_toSquare (L := L) (B := T.ground.B) l
  let K : Link (𝓕 := kinds 𝓖 𝓗 S u) (fun b : Index 1 => ⟨b.1, ![i, j] ∘ b.2⟩) (source full e₁).𝓚 (source full e).𝓚 := ⟨g.emb L, emb_mem g, fun b _ _ A => by
    obtain ⟨k, b, rfl⟩ := b.exists_eq
    exact (congrArg _ (parts_at full k b A)).trans (.trans (by rw [← emb_comp, eq]) (parts_at full (![i, j] k) b A).symm)⟩
  exact ⟨_, covers_link K (source full e₁).𝓢 _ (fun _ _ _ => emb_flow ..) _ _ (by omega) (by rw [e, e₁]; gcongr; omega), fun k =>
    AddMonoidHom.functions_ext _ _ _ fun b ψ => (congrArg _ (copyExponentMap_single k b ψ)).trans 
      ((expMap_single (𝓕 := kinds 𝓖 𝓗 S u) (g := fun b : Index 1 => ⟨b.1, ![i, j] ∘ b.2⟩) (.at' k b) ψ).trans (copyExponentMap_single (![i, j] k) b ψ).symm)⟩

end FormsAsCovers.Summit.Square
