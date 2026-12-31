import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Basic

noncomputable section
namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K L : Ground} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)}

structure HasLipschitzQuotientRank {E} (J : Taylor E u X) (β C : ℝ) : Prop where
  unit : ∀ᶠ n in hyperfilter ℕ, 0 < J.unit n ∧ J.unit n ≤ C * exc (J.source n) (J.ker β n)
  near : ∀ δ ∈ Set.Ioc 0 β, ∀ᶠ n in hyperfilter ℕ, exc (J.source n) (J.ker (β + δ) n) ≤ exc (J.source n) (J.ker β n) + C * δ * J.unit n

theorem prod_over (O : Origin K) (s) : (O.prod s).Over K.S.V.const K.S.V.field := (Varieties.Rational.over (O.fixed_prod s)).exists.choose_spec

structure Twist (K L : Ground) where
  emb : PartialFieldEmb K.S.V.field (Fun L.k)
  const {ι : Type} [Finite ι] {A : (Fun K.k).Sub ι} : K.S.V.const A → L.S.V.const (emb A)
  field {ι : Type} [Finite ι] {A : (Fun K.k).Sub ι} : K.S.V.field A → L.S.V.field (emb A)
  rawHull {N A : (Fun K.k).Sub Unit} {Λ} : K.S.V.const N → K.S.V.field A → 0 ≤ Λ → rawHull L.S.V.const Λ (emb N) (emb A) = rawHull K.S.V.const Λ N A

namespace Twist
variable (τ : Twist K L) {E Z : Sys (Fun K.k)} {H : ℕ → (Fun K.k).Sub Unit} {N A : (Fun K.k).Sub Unit} {m : ℕ}

def height (i : Fin 2) : Height K.S.V.const K.S.V.field where
  L := (L.S.V.height i).L
  emb := (L.S.V.height i).emb.comp τ.emb fun _ _ _ => τ.field
  le := K.S.V.le
  neutral c := (L.S.V.height i).neutral (τ.const c)

theorem isTaylor (h : IsTaylor E Z m H N A) (e : E.Over K.S.V.const K.S.V.field) (z : Z.Over K.S.V.const K.S.V.field) :
    IsTaylor (E.map τ.emb.toPPoint) (Z.map τ.emb.toPPoint) m (fun r => τ.emb (H r)) (τ.emb N) (τ.emb A) := by
  obtain ⟨g, S, T, Y, D, c, s, t, y, n, d, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨-, fy, -⟩ := Sys.over_sys.1 e
  obtain ⟨kn, fd, -⟩ := Sys.over_sys.1 z
  have fn := K.S.V.le kn
  have f (i) (_ : i ∈ Finset.range m) := K.S.V.field.perm_mem (g i) fy
  refine ⟨g, S, T, τ.emb Y, τ.emb D, c, s, t, τ.emb.toPPoint.on fy y, τ.emb.toPPoint.on fn n, τ.emb.toPPoint.on fd d, ?_, (Sys.map_sys τ.emb.toPPoint fn fd).symm, ?_, funext fun r => ?_⟩
  · rw [Sys.map_sys _ (Class.top _) fy]; simp
  · rw [τ.emb.map_sup (Class.finsetSup _ f) fd, τ.emb.map_finsetSup f]; simp only [τ.emb.map_perm _ fy]
  · rw [τ.emb.map_inf (Class.atLeast _ f) fn, atLeast, τ.emb.map_finsetSup fun _ _ => Class.finsetInf _ fun _ _ => K.S.V.field.perm_mem _ fy]
    simp only [τ.emb.map_finsetInf fun i _ => K.S.V.field.perm_mem (g i) fy, τ.emb.map_perm _ fy, atLeast]

theorem exists_taylor (J : Taylor E u X) (e : E.Over K.S.V.const K.S.V.field) {E'} (eq : E.map τ.emb.toPPoint = E') {β C} (h : HasLipschitzQuotientRank J β C) :
    ∃ (X' : _) (J' : Taylor E' u X'), HasLipschitzQuotientRank J' β C ∧ ∀ᶠ n in hyperfilter ℕ, J'.unit n = J.unit n ∧ J'.ker β n = τ.emb (J.ker β n) := by
  subst eq
  have o : ∀ᶠ n in hyperfilter ℕ, K.S.V.field (J.kernel n) := by
    filter_upwards [J.isTaylor, J.over] with n t o using (Sys.over_sys.1 (t.sys_eq ▸ (e.pow _).mul o)).2.1
  let J' : Taylor (E.map τ.emb.toPPoint) u fun n => (X n).map τ.emb.toPPoint :=
    { ham n r := τ.emb (J.ham n r), source n := τ.emb (J.source n), kernel n := τ.emb (J.kernel n), rel n := τ.emb (J.rel n), price := J.price, top := J.top
      «over» := Eventually.mono J.over fun n o => Sys.over_sys.2 ⟨τ.const o.source, τ.field o.kernel, o.pos.trans_eq (τ.emb.exc_apply_apply (K.S.V.le o.source) o.kernel).symm⟩
      isTaylor := by filter_upwards [J.isTaylor, J.over] with n t o using τ.isTaylor t e o
      isMinimiser := by
        filter_upwards [J.isMinimiser, o] with n m f
        have ⟨s, r⟩ := And.intro (K.S.V.le m.source) (K.S.V.le m.mem)
        exact ⟨m.nonneg, τ.const m.source, τ.const m.mem, τ.emb.mono r s m.le, by rw [τ.rawHull m.source f m.nonneg, m.eq, τ.emb.exc_apply_apply s r, τ.emb.exc_apply_apply r f]⟩ }
  have same : ∀ᶠ n in hyperfilter ℕ, J'.unit n = J.unit n ∧
      ∀ β, J'.ker β n = τ.emb (J.ker β n) ∧ exc (J'.source n) (J'.ker β n) = exc (J.source n) (J.ker β n) := by
    filter_upwards [J.isTaylor, J.isMinimiser, o] with n t m f
    have ⟨s, r⟩ := And.intro (K.S.V.le m.source) (K.S.V.le m.mem)
    have k (β) : J'.ker β n = τ.emb (J.ker β n) := (τ.emb.map_sup (t.mem e.kernel s _) r).symm
    exact ⟨congrArg _ (τ.emb.exc_apply_apply s f), fun β => ⟨k β, k β ▸ τ.emb.exc_apply_apply s (Class.sup _ (t.mem e.kernel s _) r)⟩⟩
  refine ⟨_, J', ⟨?_, fun δ d => ?_⟩, same.mono fun _ h => ⟨h.1, (h.2 _).1⟩⟩
  · filter_upwards [h.unit, same] with n h s; rwa [s.1, (s.2 _).2]
  · filter_upwards [h.near δ d, same] with n h s; rwa [s.1, (s.2 _).2, (s.2 _).2]

end Twist

variable (O : Origin K)

abbrev ground : Ground := ⟨O.G.const.lin, O.G.surf⟩

abbrev own : Origin (ground O) := { O with base := .id _, change := .refl _ }

theorem emb_eq_toFun : (own O).emb = O.G.toFun := by simp [Origin.emb]; rfl

theorem exists_change : ∃ c : Change O.G.variety K.S.V, ∀ {ι : Type} [Finite ι] (A : O.Ω.Sub ι), c.toPartialFieldEmb A = O.emb A := by
  obtain ⟨e, h⟩ := O.change
  exact ⟨e.comp O.G.toSurf, fun A => (e.comp_apply O.G.toSurf trivial).trans congr($h (O.G.toFun A))⟩

theorem exists_twist (σ : Member) : ∃ τ : Twist (ground O) K, (∀ A : O.Ω.Sub Unit, τ.emb (O.G.toFun A) = O.emb (O.G.act σ A)) ∧
    ∀ s, ((own O).prod s).map τ.emb.toPPoint = O.prod (s.map (· * σ)) := by
  obtain ⟨c, h⟩ := exists_change O
  obtain ⟨τ, e⟩ : ∃ τ : PartialFieldEmb O.G.surf.V.field (Fun K.k), ∀ {ι : Type} [Finite ι] (A : O.Ω.Sub ι), τ (O.G.toFun A) = c.toPartialFieldEmb (O.G.act σ A) :=
    ⟨(((O.emb.comp (O.G.act σ)).toPartialFieldEmb ⊤).comp O.G.toFun.invOn fun _ _ _ _ => trivial).restrict O.G.surf_field.le,
      fun A => congr(O.emb (O.G.act σ $O.G.toFun.invOn_apply)).trans (h _).symm⟩
  refine ⟨⟨τ, ?_, ?_, ?_⟩, fun A => (e A).trans (h _), fun s => ?_⟩
  · rintro ι _ _ ⟨A, a, rfl⟩; exact e A ▸ c.const (O.G.const_act σ a)
  · rintro ι _ _ ⟨A, -, rfl⟩; exact e A ▸ c.field trivial
  · rintro _ _ Λ ⟨N, n, rfl⟩ ⟨A, -, rfl⟩ l
    exact e N ▸ e A ▸ (c.rawHull (O.G.const_act σ n) trivial l).trans ((O.G.rawHull_act N A).trans (O.G.toSurf.rawHull n trivial l).symm)
  · rw [Origin.prod, Origin.prod, emb_eq_toFun, ← Members.act_prod]
    obtain ⟨N, A, p⟩ := (O.G.prod s).exists_rep
    simp only [← p, SitedFieldEmbedding.sysMap_sys, ← h, ← e]
    exact Sys.map_sys _ ⟨N, trivial, rfl⟩ ⟨A, trivial, rfl⟩

end RankTwoForms.Tails.Block
