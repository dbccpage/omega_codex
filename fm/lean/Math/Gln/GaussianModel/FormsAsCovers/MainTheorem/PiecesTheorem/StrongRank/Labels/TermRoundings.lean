import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SubmoduleRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.GermApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.LevelFromTerm

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Closed
open Products.Lat (Stage Mult Dir)
open Products.Steps (tick)
open FormsAsCovers.Summit.Prime.Ends (Ready corner)
open FormsAsCovers.Summit.Strong (HasRoundings)
open Fibres.Finer.FibreRefinement (IsLeg)
local notation "Cvx" => Grand.Limit.IsConvex

noncomputable irreducible_def labelCount (d : ℕ) [NeZero d] : ℕ := (Summit.Strong.exists_roundings d).choose
noncomputable irreducible_def roundingConstCost (d : ℕ) [NeZero d] : ℝ := (Summit.Strong.exists_roundings d).choose_spec.choose

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι}
  {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ γ : ℝ} {D : ℕ}

theorem roundingConstCost_nonneg : 0 ≤ roundingConstCost d := roundingConstCost_def d ▸ (Summit.Strong.exists_roundings d).choose_spec.choose_spec.1

section
variable {steps b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝔽} (T : J.Data z count apart inf κ θ γ D steps b n Φ) (u v : Deg H)

structure Job.Data.HasLegs (_ : J.Data z count apart inf κ θ γ D steps b n Φ) (u v : Deg H) : Prop where
  legs : IsLeg X u.1 ∧ IsLeg X v.1
  fast : (J.β n + 1) • u = F.deg (J.L.up 1) n
  slow : (steps + 1) • v = F.deg (Dir.slow.by 1) n
  tie : Fibres.Finer.FibreRefinement.AreLegs u v Φ.baseComparison₃

variable {T u v} in
theorem Job.Data.HasLegs.exists_corner (k : T.HasLegs u v) : ∃ m φ, (X.val m · φ) = (corner F J.g n (Φ.baseComparison₃.legs true) + steps • v - F.deg J.g n).1 :=
  (k.tie 0 1).imp fun _ => .imp fun _ e => e.trans <| congrArg Subtype.val <| by
    have split : F.deg J.g n = F.deg (Function.update J.g .slow 0) n + F.deg (Dir.slow.by 1) n := by
      rw [← F.deg_add]; congr 1; ext1 i; cases i <;> simp [J.legs.1]
    rw [split, ← k.slow, Ends.corner, show Φ.baseComparison₃.legs true (1, 0) = Φ.baseComparison₃.deg ((0 : ℕ), (1 : ℕ)) by rw [Nat.cast_zero, Nat.cast_one]; rfl]; module

def Job.Data.Mirrored (𝒯 : Deg H → Set (Transport.Test H)) (a : ℝ) (k : ℕ) (η : ℝ) (Z : ∀ a, Submodule (E.Y n).flat.Cᵐᵒᵖ (T.V.L.wide.obj a))
    (j : Site ↪ Site) (Q : (((h.stage.pow ν').pow ν).Y n).Cx H) : Prop :=
  HasRoundings (V := T.V.L.wide) Z j (J.ω.step • J.𝔥 n) u v (corner F J.g n (Φ.baseComparison₃.legs true) + k • J.𝔥 n) steps (J.β n) 𝒯 (T.V.w • Q.obj.chi)
    (roundingConstCost d * (T.m' * η)) (a * (roundingConstCost d * (T.m' * η)))

end

variable (J f 𝔽 z count apart inf κ θ γ D) in
set_option maxHeartbeats 3200000 in
theorem Job.eventually_mirrored (three : 2 < d) (pos : J.g.Pos) {p : Deg H} {𝒯 U} {a s ε : ℝ} (norm : Summit.Strong.HasNorm X 𝒯 U ∅ p a) (a0 : 0 < a) (cv : Cvx p.1)
    (tall : Summit.Strong.DominatesPolarisation F p fun n => J.ω.step • J.𝔥 n + (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n)) (has : ∀ n, Cvx ((J.ω.step • J.𝔥 n).1 - U))
    (long : ∀ n, ∃ t : ℝ, Cvx (t • (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n) - p).1) {k} (fits : k + labelCount d * J.ω.step ≤ J.ω.q) (s0 : 0 < s) (ε0 : 0 < ε) (μ Λ : ℝ) :
    ∀ᶠ n in F.𝒰, ∀ {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝔽} {steps b} (T : J.Data z count apart inf κ θ γ D steps b n Φ) {u v Q x},
      T.HasLegs u v → Products.Rough.IsTame (F.deg 1 n) s (μ * ((h.stage.pow ν').pow ν).unit n) Q → ∀ η ∈ Set.Icc ε Λ, x ≤ η * J.m →
      (J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (fun _ => J.site.rel) x n Q → ∀ j, T.Mirrored u v 𝒯 a k η (fun _ => ⊥) j Q) ∧
      ∀ {Ω : Type} [OpField Ω] {ψ : _ →ₒ Ω} {line : Yoneda.Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved}
        {U g} {Z : ℕ → ℕ → ((h.stage.pow ν').pow ν).Sub} (G : T.twists.Pinned (V := h.all ν ν' n) (J.N n).1 line U g fun i a => (Z (J.t * a) (2 ^ i) n).1 _),
        J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (Z ·) x n Q →
        (∀ᶠ i in atTop, ∀ a ≤ J.ω.q, |Products.xs ⊤ ((Z (J.t * a) (2 ^ i) n).1 (F.deg (J.site.far i) n + a • J.𝔥 n)) - Products.xs ⊤ ((J.site.row J.M (J.t * a)).space (Z (J.t * a)) n i)| ≤
          J.M.δ * J.m / 2 * J.site.unit n i) → J.M.δ ≤ η → J.M.C * (T.V.excess J.M.l U + (J.M.C * J.M.ε + 2 * J.M.δ) * T.m') < η * T.m' →
        ∀ᶠ t in atTop, ∀ j : Site ↪ Site, (∀ t, j t ∉ G.sites ∪ TestsBoundedBy.odd '' G.sites) → T.Mirrored u v 𝒯 a k η (G.shown (F.deg (J.site.far t) n)) j Q := by
  obtain ⟨m0, -, t0, -⟩ := J.pos
  have all := (Summit.Strong.exists_roundings d).choose_spec.choose_spec.2 J.site (𝔥 := J.𝔥) μ (Λ * J.m) (tick .one J.ω.q 1) J.ω.step k norm a0 cv s0 (mul_pos ε0 m0) pos J.legs.1
    (by simp) J.tiny.1 J.tiny.2 J.step tall
  rw [← roundingConstCost_def, ← labelCount_def] at all
  filter_upwards [all, (eventually_all_finset (.Iic J.ω.q)).2 fun a l => Summit.Strong.eventually_same (S := J.site.row J.M (J.t * a))
    (J.stable.whole.family _ (J.mesh.1 ▸ Nat.mul_le_mul_left J.t (Finset.mem_Iic.1 l))) (by simp [J.legs.1]) (J.tiny.1.nsmul a) (mul_pos ε0 m0)]
  intro n all same i home Φ steps b T u v Q x legs tame η mem small
  obtain ⟨_, _, unit⟩ := legs.exists_corner
  have η0 := ε0.trans_le mem.1; have fills := (J.follows n).2
  have taut : Model.Over.IsTaut (((E.pow ν').pow ν).M n) := h.taut_pow ν ν' n
  have : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  have : ∀ a, IsLat (E.Y n).flat.C (T.V.L.wide.obj a) := have := T.V.taut.space; inferInstance
  have start : Cvx (corner F J.g n (Φ.baseComparison₃.legs true)).1 := by rw [← sub_add_cancel (Ends.corner ..)]; exact T.high.add (Φ.baseComparison₃.isConvex zero_le_one)
  have key {K S K' j} {Z : ℕ → ℕ → ((h.stage.pow ν').pow ν).Sub} (kept : Summit.Strong.KeptOff (V := h.all ν ν' n) K (TestsBoundedBy.odd '' S))
      (copies : Summit.Strong.Copies (V' := T.V.L.wide) K K' j T.V.w) (r : J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (Z ·) x n Q)
      (near : ∀ a ≤ J.ω.q, ∀ᶠ i in atTop, letI U := (Z (J.t * a) (2 ^ i) n).1 (F.deg (J.site.far i) n + a • J.𝔥 n)
        Products.xs ⊤ ((J.site.row J.M (J.t * a)).space (Z (J.t * a)) n i) ≤ Products.xs ⊤ U + η * J.m * J.site.unit n i ∧
          Ends.gap (V := h.all ν ν' n) (K _) U ≤ η * J.m * J.site.unit n i) : T.Mirrored u v 𝒯 a k η K' j Q := by
    obtain ⟨π, models⟩ := Summit.Strong.exists_models (S := J.site) (n := n) (T := Z) (η := η * J.m) (Z := K) r t0 J.mesh.1 (J.step n) small near
    have := all (V := T.V.L.wide) π (η * J.m) ⟨by grw [mem.1], by grw [mem.2]⟩ kept copies T.V.pos rfl (has n) (long n) legs.legs.1 legs.legs.2 legs.fast legs.slow start unit r.1 tame
      fun j l => models j (l.trans fits)
    rwa [show ∀ r : ℝ, r * (η * J.m) = J.m * r * η from fun _ => by ring, mul_div_assoc, ← mul_div_assoc T.V.w, T.weight] at this
  have chain : Yoneda.IsChain (E.Y n) (J.ω.level d · • J.𝔥 n) := Ends.isChain (J.ample n).2.1.nef
    (Ends.isBase_of (w := 0) (J.ample n).2.1 (J.ample n).1 .zero (by simpa using Ends.vol_legs three (legs.legs.1.nsmul 0) (legs.legs.1.nsmul 0))).2.2 _
  have wide := Ends.isWide F.big taut fills T.V.cast
  refine ⟨fun r j => key (S := ∅) (Z := fun _ => J.site.rel) (fun _ _ _ m _ => wide m) (Summit.Strong.copies_whole (σ := T.V.cast)
    (E := h.term ν ν' J.Δ J.site J.M J.m J.ω.q n (J.𝔥 n) T.V.axes.x) F.big taut fills) r fun a l => (same a (Finset.mem_Iic.2 l)).mono fun i k => ⟨?_, ?_⟩, fun {_ _ _ _ U g Z} G r same le lt => ?_⟩
  · have := J.site.unit_pos n i
    rw [show F.deg (J.site.far i) n + a • J.𝔥 n = F.deg ((J.site.row J.M (J.t * a)).far i) n + (a • J.e) n by
      simp only [J.step, Products.Generic.Site.far, F.deg_add, F.deg_by, Pi.smul_apply, ← J.mesh.1]; push_cast; rw [mul_div_mul_left _ _ (by positivity)]; module]
    exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by grw [mem.1]) this.le))
  · exact (add_le_add (Products.relLength_eq_zero_of_le le_rfl).le (Products.relLength_eq_zero_of_le le_rfl).le).trans (by have := J.site.unit_pos n i; rw [add_zero]; positivity)
  rw [T.V.excess_eq (U := U) (r := G.r) fun b => G.rank (J.ω.edge_injective b)] at lt
  filter_upwards [G.near_model (g := F.deg J.g n) (μ := J.m * ((h.stage.pow ν').pow ν).unit n) F.big taut fills (((E.pow ν').pow ν).isTame.regular n) three (J.ample n).2.1 (J.ample n).1
    (legs.fast ▸ legs.legs.1.nsmul _) (legs.slow ▸ legs.legs.2.nsmul _) (F.convex_deg _ n) (fun i => by
      have := Summit.Strong.deg_legs J.site (2 ^ i) n; push_cast at this
      simp only [Products.Generic.Site.far, F.deg_add, Nat.cast_one, one_mul, this]; module) ⟨mul_pos m0 (Stage.pos _ n), fun _ => mul_left_comm ..⟩
      (T.mem.1.trans_lt' (div_pos m0 (mul_pos two_pos J.pos.2.2.2))) lt] with t near j off
  refine key (fun _ _ _ => (G.isSystem wide).keeps) (Summit.Strong.copies_shown F.big taut fills G off _) r fun a l => ?_
  filter_upwards [same, near a (Finset.mem_Iic.2 l)] with i same near
  have := J.site.unit_pos n i
  exact ⟨(sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (same a l)).2).trans (by grw [le, half_le_self (by positivity)]), near.trans_eq (mul_assoc ..).symm⟩

end FormsAsCovers.Summit.Prime.Term
