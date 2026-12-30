import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.KernelSubstitution
import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.Descent.CoefficientFields
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Heights.Thick

section
variable {L : Lin} [Tensor L] {k F F' : SubField L} {X Y : Sys L} {c c' ε Λ : ℝ} {ι κ : Type} [Finite ι] [Finite κ]

theorem covers_of_unnormalizedHull_le (x : X.Over k F) (y : Y.Over k F') (r : X.rank ≤ Y.rank + c') (p : 0 ≤ c') (s : c + c' ≤ ε * Y.rank)
    (h : ∀ M : Sys L, M.Over k ⊤ → ∀ Λ ≥ 0, (Y * M).raw k Λ ≤ (X * M).raw k Λ + Λ * (c * M.rank)) : Sys.Covers k ε X Y := fun M m Λ l => by
  have b := h M m Λ l
  rw [(y.top.mul m).raw_eq_rank_mul_hull, (x.top.mul m).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul] at b
  replace b : Y.rank * (Y * M).hull k Λ ≤ X.rank * (X * M).hull k Λ + Λ * c := le_of_mul_le_mul_left (by linarith) m.pos
  have z : 0 ≤ (X * M).hull k Λ := Sys.hull_nonneg l
  exact le_of_mul_le_mul_left (by nlinarith [Sys.hull_le (x.top.mul m).source l]) y.pos

theorem rawHull_comap_eq {N : L.Sub κ} (l : 0 ≤ Λ) (φ : Mat κ ι) (B) : rawHull k Λ N (comap φ B) = rawHull k Λ (N.map φ) B :=
  (le_rawHull fun J j => (rawHull_le l (k.comap (f := φ) j)).trans (by grw [excess_comap_le₄ φ J B, excess_map_left])).antisymm <|
    le_rawHull fun J j => (rawHull_le l (k.map (f := φ) j)).trans (by grw [excess_map_le₃, excess_map_left])

end

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {T : Set Site}

variable (S f T) in
structure Approaches (K' : ℕ → k.Sub Unit) (K : k.Sub Unit) (A : Ω.Sub Unit) : Prop where
  tendsto {N Λ} : f.range N → On Tᶜ N → 0 ≤ Λ → Tendsto (fun j => rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k (K' j) ⊔ fn S f A)) atTop
    (𝓝 (rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k K ⊔ fn S f A)))
  le : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ j, ∀ᶠ R in Site.large, ∀ N m Λ, On Tᶜ N → On Rᶜ m → 0 ≤ Λ →
    rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k K ⊔ fn S f A ⊔ m) ≤
      rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k (K' j) ⊔ fn S f A ⊔ m) + Λ * (c j * (1 - rk m))

theorem Dominates.approaches {ι : Type} [Finite ι] {X : ℕ → k.Sub ι} {Y E A} (h : Dominates T f.range X Y) (t : T.Countable) (o : On Tᶜ E) (a : On Tᶜ A)
    (φ : Mat Unit ι) : Approaches S f T (fun j => (X j ⊔ f E).comap φ) ((Y ⊔ f E).comap φ) A := by
  obtain ⟨B, b, e⟩ : ∃ B, On Tᶜ B ∧ ∀ X, Fun.const k ((X ⊔ f E).comap φ) ⊔ fn S f A = (Fun.const k X ⊔ fn S f B).comap φ := by
    refine ⟨S.const.incl E ⊔ A.map φ, Class.sup _ (S.const.incl.on o) (Class.map _ a), fun X => ?_⟩
    have (U : (Fun k).Sub ι) (V) : (U ⊔ Lin.Sub.map φ V).comap φ = U.comap φ ⊔ V := by
      refine le_antisymm (fun v m => ?_) (sup_le (Lin.Sub.comap_mono _ le_sup_left) fun v m => (le_sup_right : V.map φ ≤ _) ⟨v, m, rfl⟩)
      obtain ⟨u, p, _, ⟨w, q, rfl⟩, e⟩ := Lin.Sub.mem_sup.1 m
      exact Lin.Sub.mem_sup.2 ⟨v - w, by simpa [← e] using p, w, q, by simp⟩
    simp [fn, ← sup_assoc, this]
  have lim {N Λ} (c : f.range N) (o : On Tᶜ N) (l : 0 ≤ Λ) := h.tendsto_rawHull t o l c (S := S.surf) ⟨B, trivial, rfl⟩ (S.toFun.on b)
  refine ⟨fun c o l => ?_, fun j => exc (Fun.const k (X j)) (fn S f B) - exc (Fun.const k Y) (fn S f B), ?_, fun j => ?_⟩
  · simp only [e, rawHull_comap_eq l, ← Hom.map_map]; exact lim (Class.map _ c) (Class.map _ o) l
  · have := lim (Class.top _) (Class.top _) zero_le_one
    simp only [Lax.map_top, unnormalisedHull_of_le_one (Class.top _) zero_le_one le_rfl] at this
    simpa [exc] using this.const_sub (exc ⊤ (Fun.const k Y ⊔ fn S f B))
  filter_upwards [Site.eventually_subset t, eventually_on (Fun.const k (X j)), eventually_on (Fun.const k Y), eventually_on (fn S f B)] with R s x y z N m Λ n off l
  have := h.rawHull_le t (Class.map _ (f := φ) n) l j (B := fn S f B ⊔ m.pow ι) (by sites [(Fun.map f).on (S.toFun.on b)])
  have p {X} (x : On R X) : exc X (fn S f B ⊔ m.pow ι) = exc X (fn S f B) * (1 - rk m) := by
    rw [← excess_sup_pow₂ (by sites) (by sites), exc, exc, ← sup_sup_distrib_right, sup_assoc]
  have q {X} (x : On R X) : (X ⊔ fn S f B).comap φ ⊔ m = (X ⊔ (fn S f B ⊔ m.pow ι)).comap φ := by rw [← sup_assoc, comap_sup_pow (by sites)]; simp
  rw [p x, p y] at this
  rw [e, e, q x, q y, rawHull_comap_eq l, rawHull_comap_eq l, ← Hom.map_map]; linarith

namespace Approaches
variable {K' : ℕ → k.Sub Unit} {K N : k.Sub Unit} {A : Ω.Sub Unit} {ε Λ : ℝ} (t : T.Countable) (c : f.range N) (n : On Tᶜ N)
  (pos : 0 < exc (Fun.const k N) (Fun.const k K ⊔ fn S f A))
include c n

omit [IsRich k] in
theorem tendsto_excess₂ (h : Approaches S f T K' K A) :
    Tendsto (fun j => exc (Fun.const k N) (Fun.const k (K' j) ⊔ fn S f A)) atTop (𝓝 (exc (Fun.const k N) (Fun.const k K ⊔ fn S f A))) := by
  simpa only [unnormalisedHull_of_le_one (k := (Fun.const k).range) ⟨N, trivial, rfl⟩ zero_le_one le_rfl, one_mul] using h.tendsto c n zero_le_one

include t pos

theorem covers (h : Approaches S f T K' K A) (e : 0 < ε) : ∀ᶠ j in atTop,
    Sys.Covers (Fun.const k).range ε (sys (Fun.const k N) (Fun.const k (K' j) ⊔ fn S f A)) (sys (Fun.const k N) (Fun.const k K ⊔ fn S f A)) := by
  obtain ⟨γ, lim, le⟩ := h.le
  have p := half_pos (mul_pos e pos)
  have kN : (Fun.const k).range (Fun.const k N) := ⟨N, trivial, rfl⟩
  filter_upwards [lim.eventually_le_const p, (h.tendsto_excess₂ c n).eventually (Ioc_mem_nhds pos (lt_add_of_pos_right _ p))] with j small r
  refine covers_of_unnormalizedHull_le (F := ⊤) (F' := ⊤) (c := γ j) (Sys.over_sys.2 ⟨kN, trivial, r.1⟩) (Sys.over_sys.2 ⟨kN, trivial, pos⟩)
    (by simpa only [Sys.rank_sys] using r.2) p.le (by rw [Sys.rank_sys]; linarith) fun M m Λ l => ?_
  obtain ⟨R, cR, le, s, oN, a, b⟩ := Site.exists_large <| (le j).and <| (Site.eventually_subset t).and <| (eventually_on (Fun.const k N)).and <|
    (eventually_on (Fun.const k K ⊔ fn S f A)).and (eventually_on (Fun.const k (K' j) ⊔ fn S f A))
  obtain ⟨_, B, U, -, d, oM, oB, rfl⟩ := M.exists_off cR
  obtain ⟨M, -, rfl⟩ := (Sys.over_sys.1 m).1
  obtain ⟨C, -, oC, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top cR (On.compl oM d)
  have z : Fun.const k M ⊓ (Fun.const k M ⊓ B ⊔ C) = Fun.const k M ⊓ B := by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, i.symm.inf_eq_bot, sup_bot_eq]
  have same {V} (v : On R V) : (sys (Fun.const k N) V * sys (Fun.const k M) B).raw (Fun.const k).range Λ =
      rawHull (Fun.const k).range Λ (Fun.const k (N ⊓ M)) (V ⊔ (Fun.const k M ⊓ B ⊔ C)) := by
    rw [mul_comm, ← Sys.unnormalizedHull_mul_congr (k := (Fun.const k).range) ⟨M, trivial, rfl⟩ (Sys.source_mem_sys.2 kN) l z, mul_comm,
      sys_mul oN v (by sites) (by sites), Sys.raw_sys_eq_unnormalisedHull, Hom.map_inf]
  have r : exc (Fun.const k M) B = 1 - rk (Fun.const k M ⊓ B ⊔ C) := by rw [excess_eq_rank_sub_rank_inf₂]; nth_rw 1 [← z]; rw [← excess_eq_rank_sub_rank_inf₂, exc, ← sup_assoc, sup_inf_self, i.sup_eq_top]; simp
  rw [same a, same b, Sys.rank_sys, r]
  exact le _ _ _ (by sites [(Fun.const k).on_iff.1 oM]) (by sites) l

theorem tendsto_hull (h : ∀ A, On Tᶜ A → Approaches S f T K' K A) (a : On Tᶜ A) {M : Sys Ω} (m : M.Over S.const ⊤) (l : 0 ≤ Λ) :
    Tendsto (fun j => ((S.toMap f).sys M * sys (Fun.const k N) (Fun.const k (K' j) ⊔ fn S f A)).hull (Fun.const k).range Λ) atTop
      (𝓝 (((S.toMap f).sys M * sys (Fun.const k N) (Fun.const k K ⊔ fn S f A)).hull (Fun.const k).range Λ)) := by
  obtain ⟨R, cR, s, oN, y, x⟩ := Site.exists_large <| (Site.eventually_subset t).and <| (eventually_on (Fun.const k N)).and <|
    (eventually_on (Fun.const k K ⊔ fn S f A)).and (eventually_countable_forall.2 fun j => eventually_on (Fun.const k (K' j) ⊔ fn S f A))
  obtain ⟨M, B, U, -, d, oM, oB, rfl⟩ := M.exists_off cR
  obtain ⟨M, rfl⟩ : ∃ M', S.const.incl M' = M := ⟨_, S.const.incl_toLin (Sys.over_sys.1 m).1⟩
  have same {K} (v : On R (Fun.const k K ⊔ fn S f A)) : ((S.toMap f).sys (sys (S.const.incl M) B) * sys (Fun.const k N) (Fun.const k K ⊔ fn S f A)).hull (Fun.const k).range Λ =
      rawHull (Fun.const k).range Λ (Fun.const k (N ⊓ f M)) (Fun.const k K ⊔ fn S f (A ⊔ B)) / (exc (Fun.const k N) (Fun.const k K ⊔ fn S f A) * exc (S.const.incl M) B) := by
    rw [mul_comm, S.toMap_sys, Sys.hull_eq_div, Sys.rank_mul, sys_mul_of_disjoint d oN v ((Fun.map f).on (S.toFun.on oM)) ((Fun.map f).on (S.toFun.on oB)),
      Sys.rank_sys, Sys.rank_sys, Emb.excess_hom_eq, Emb.excess_hom_eq]
    simp [fn, sup_assoc]
  simp only [same y, same (x _)]
  exact ((h _ (by sites)).tendsto (Class.inf _ c ⟨M, trivial, rfl⟩) (by sites [f.on (S.const.incl.on_iff.1 oM)]) l).div (((h A a).tendsto_excess₂ c n).mul_const _)
    (mul_pos pos (Sys.over_sys.1 m).2.2).ne'

end Approaches

def Imitable {F K : Coeff S} (σ : F.Hom K) (X : Sys (Fun K.k)) : Prop := ∃ Z : ℕ → Sys (Fun F.k), (∀ᶠ j in atTop, (Z j).Over F.surf.V.const F.surf.V.field) ∧
  (∀ ε > 0, ∀ᶠ j in atTop, Sys.Covers K.surf.V.const ε (Fun.sys σ.emb.toPoint (Z j)) X) ∧ ∀ M : Sys Ω, M.Over S.const ⊤ → ∀ Λ ≥ 0,
    Tendsto (fun j => ((S.toMap K.f).sys M * Fun.sys σ.emb.toPoint (Z j)).hull K.surf.V.const Λ) atTop (𝓝 (((S.toMap K.f).sys M * X).hull K.surf.V.const Λ))

theorem over_formula {N K : k.Sub Unit} {A} (pos : 0 < exc (Fun.const k N) (Fun.const k K ⊔ fn S f A)) :
    (sys (Fun.const k N) (Fun.const k K ⊔ fn S f A)).Over (S.surf.map f).V.const (S.surf.map f).V.field := by
  rw [Surf.const_eq, (S.surf.isChange f).field_eq]
  exact Sys.over_sys.2 ⟨⟨N, trivial, rfl⟩, Class.sup _ (SubField.sup_left ⟨K, trivial, rfl⟩) (SubField.sup_right ⟨_, ⟨A, trivial, rfl⟩, rfl⟩), pos⟩

variable (f T) in
def exprOff {β : Type} (R : β → k.Sub Unit) : Class k :=
  (f.range.toClass ⊓ On Tᶜ).adjoin fun p : β × {g : Equiv.Perm Site // ∀ s ∈ T, g s = s} => perm p.2.1 (R p.1)

theorem imitable_of_covers {F K : Coeff S} {σ : F.Hom K} {β : Type} {R' : ℕ → β → F.k.Sub Unit} {R N J A} (h : Covers T K.f.range (fun j p => σ.emb (R' j p)) R)
    (t : T.Countable) (c : K.f.range N) (n : On Tᶜ N) (j : exprOff K.f T R J) (a : On Tᶜ A) (pos : 0 < exc (Fun.const K.k N) (Fun.const K.k J ⊔ fn S K.f A)) :
    Imitable σ (sys (Fun.const K.k N) (Fun.const K.k J ⊔ fn S K.f A)) := by
  obtain ⟨r, p, _, ⟨⟨E, -, rfl⟩, o⟩, e⟩ := Class.adjoin_iff_pi.1 j
  let J' (j) := (F.f E).relImage (tuple (p · |>.1) (p · |>.2.1) (R' j))
  have comm {ι} [Finite ι] (X : S.const.lin.Sub ι) : σ.emb (F.f X) = K.f X := congr($σ.comm X)
  have near (A) (a : On Tᶜ A) : Approaches S K.f T (fun j => σ.emb (J' j)) J A := by
    have (X : K.k.Sub (Fin r × Unit)) : (X.map .inl ⊔ K.f E).comap .inr = (K.f E).relImage X := by
      ext y; rw [mem_comap_inr, mem_relImage, Lin.Sub.Rel, Lin.Sub.mem_sup]
      refine ⟨?_, fun ⟨x, m, r⟩ => ⟨_, ⟨-x, neg_mem m, rfl⟩, _, r, by ext (_ | _) <;> simp⟩⟩
      rintro ⟨_, ⟨x, m : x ∈ X, rfl⟩, z, r, e⟩
      exact ⟨-x, neg_mem m, by rw [Lin.Sub.Rel]; convert r; rw [eq_sub_of_add_eq' e]; ext (_ | _) <;> simp⟩
    simpa only [this, J', ← e, Hom.map_relImage, tuple, Lax.map_pi, SitedFieldEmbedding.map_perm, comm] using
      (dominates_tuple h (p · |>.1) (p · |>.2.2) .inl).approaches t (K.f.on_iff.1 o) a .inr
  have ⟨N', _, eN⟩ := c
  have map (j) : Fun.map σ.emb (Fun.const _ (F.f N')) = Fun.const _ N ∧ Fun.map σ.emb (Fun.const _ (J' j) ⊔ fn S F.f A) = Fun.const _ (σ.emb (J' j)) ⊔ fn S K.f A := by
    simp [fn, Fun.map_map σ.comm, comm, eN]
  have eq (j) : Fun.sys σ.emb.toPoint (sys (Fun.const _ (F.f N')) (Fun.const _ (J' j) ⊔ fn S F.f A)) = sys (Fun.const _ N) (Fun.const _ (σ.emb (J' j)) ⊔ fn S K.f A) := by
    have (X : (Fun F.k).Sub Unit) : Fun.point σ.emb.toPoint X = Fun.map σ.emb X := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp
    rw [← (map j).1, ← (map j).2, ← this, ← this]; exact Sys.map_sys _ trivial trivial
  refine ⟨fun j => sys (Fun.const _ (F.f N')) (Fun.const _ (J' j) ⊔ fn S F.f A), ?_, ?_⟩
  · filter_upwards [((near A a).tendsto_excess₂ c n).eventually_const_lt pos] with j p
    exact over_formula (by rwa [← (map j).1, ← (map j).2, Emb.excess_hom_eq] at p)
  · simp only [eq, Surf.const_eq]
    exact ⟨fun ε => (near A a).covers t c n pos, fun M m Λ => Approaches.tendsto_hull t c n pos near a m⟩

end RankTwoForms.Descent.Image
