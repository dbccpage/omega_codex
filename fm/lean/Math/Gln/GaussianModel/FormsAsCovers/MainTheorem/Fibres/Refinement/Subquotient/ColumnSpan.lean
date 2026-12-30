import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.FlatSheafTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.PureLifting

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Matrix Submodule
open Yoneda (mass)
open Grand.Limit (Divisors)
open Products.Lat (Divides sec_of conv)

local notation "I" => ℕ × ℕ × ℕ

theorem macaulay_rows {K : Type} [OpField K] {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module Kᵐᵒᵖ (V n)] [∀ n, Module.Finite Kᵐᵒᵖ (V n)] {k}
    (y : ∀ n, Fin k → V n →ₗ[Kᵐᵒᵖ] V (n + 1)) (comm : ∀ n i j v, y (n + 1) i (y n j v) = y (n + 1) j (y n i v)) (S : ∀ n, Submodule Kᵐᵒᵖ (V n))
    (eq : ∀ n, S (n + 1) = ⨆ i, (S n).map (y n i)) (n : ℕ) : (n + 1) * mass (S (n + 1)) ≤ (n + k) * mass (S n) := by
  let x (i) : Module.End Kᵐᵒᵖ (∀ n, V n) := .pi fun | 0 => 0 | n + 1 => y n i ∘ₗ .proj n
  have step (i n) : ((S n).map (.single _ V n)).map (x i) = ((S n).map (y n i)).map (.single Kᵐᵒᵖ V (n + 1)) := by
    rw [← map_comp, ← map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun | 0 => by simp [x] | m + 1 => by obtain rfl | e := eq_or_ne m n; exacts [by simp [x], by simp [x, e]])
  have := Far.macaulay (Rk (A := K)) (x := x) (Y := fun n => (S n).map (.single _ V n)) (S := ⊥)
    (fun i j => LinearMap.ext fun v => funext fun | 0 => rfl | 1 => (map_zero (y 0 i)).trans (map_zero (y 0 j)).symm | n + 2 => comm n i j _)
    (fun i n => map_le_iff_le_comap.1 ((step i n).trans_le (map_mono (eq n ▸ le_iSup (fun i => (S n).map (y n i)) i)))) .univ n (fun _ _ => bot_le)
    fun n => Rk.eq_zero (by simp [step, eq n, Submodule.map_iSup])
  simp only [Pi.bot_apply, Rk.map_bot, LinearMap.ker_single, Finset.card_fin] at this
  simpa [ENNReal.toReal_add] using! ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Rk.ne_top _ _)) this

namespace Inner
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {a b c g : Deg H} (R : Inner Y H A) (U : Set Site)
  (x : Fin (R.n a) → Op A.L) {f : I → Y.Ring} {J : Site ↪ Site}

def swept (b : Deg H) := span (Op A.L)ᵐᵒᵖ ((R.act a b · *ᵥ x) '' {p | Joins a b p ∧ Lies Uᶜ p})

variable {U}

theorem map_swept (j : Joins b c f) : (R.swept U x b).map (Mx.lin (R.act b c f)) = span _ ((fun p => R.act a c (f * p) *ᵥ x) '' {p | Joins a b p ∧ Lies Uᶜ p}) := by
  rw [swept, map_span, Set.image_image]; exact congrArg _ (Set.image_congr fun p k => show R.act b c f *ᵥ _ = _ by rw [mulVec_mulVec, R.mul k.1 j])

theorem spanRank_unit (j : Joins b c f) : R.spanRank U x (fun _ : Unit => b) (fun _ : Unit => c) (fun _ _ => f) = mass ((R.swept U x b).map (Mx.lin (R.act b c f))) := by
  have one {α : Type} (v : α → Op A.L) : Mx.img (replicateCol Unit v) = (Op A.L)ᵐᵒᵖ ∙ v := Submodule.ext fun w => .trans
    ((((Equiv.funUnique Unit _).trans MulOpposite.opEquiv).exists_congr fun t => Eq.congr_left (show Mx.lin (replicateCol Unit v) t = MulOpposite.op (t ()) • v from
      funext fun i => Fintype.sum_unique fun j => v i * t j))) mem_span_singleton.symm
  refine .trans (congrArg mass ?_) (Products.Rough.length_map_of_injective (LinearMap.funLeft_injective_of_surjective (Op A.L)ᵐᵒᵖ (Op A.L)
    (fun r : Σ _ : Unit, Fin (R.n c) => r.2) fun i => ⟨⟨(), i⟩, rfl⟩) _)
  simp only [one, ← span_range_eq_iSup, R.map_swept x j, map_span]
  exact congrArg _ (Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨_, ⟨_, p.2, rfl⟩, e⟩, by rintro ⟨_, ⟨p, k, rfl⟩, e⟩; exact ⟨⟨((), p), k⟩, e⟩⟩)

theorem swept_eq (off : .range J ⊆ Uᶜ) {y : Fin (d + 1) → _} (div : Divides Y y g (d • g.1)) (j : ∀ i, Joins b c fun _ => (y i).1)
    (k : Grand.Limit.IsConvex (b - a - d • g).1) (e : b + g = c) : R.swept U x c = ⨆ i, (R.swept U x b).map (Mx.lin (R.act b c fun _ => y i)) := by
  simp only [R.map_swept x (j _)]
  refine le_antisymm (span_le.2 ?_) (iSup_le fun i => span_mono ?_) <;> rintro _ ⟨p, ⟨m, on⟩, rfl⟩; swap
  · exact ⟨_, ⟨⟨m.1, (j i).2, fun q => Y.all.mul_mem_sub (m.3 q) ((j i).3 q)⟩, 
      on.of fun g e => funext fun q => (smul_mul' g (y i).1 (p q)).trans (congrArg₂ _ (Yoneda.smul_center ..) (congrFun e q))⟩, rfl⟩
  choose s mem eq using fun q => div.out k (p q) (sec_of (m.3 q) (by simp [← e]; abel))
  obtain ⟨V, sub, count, on⟩ := on.exists_countable
  obtain ⟨γ, fix, far⟩ := Free.exists_into count (Nominal.lies fun i q => s q i) J
  have joins (i) : Joins a b (γ • (s · i)) := ⟨m.1, (j i).1, fun q => Y.hasSwaps.copy γ (sec_of (mem q i) (by simp))⟩
  have sum (E : Finset _) : Joins a c (∑ i ∈ E, (fun _ => (y i).1) * γ • (s · i)) ∧
      R.act a c (∑ i ∈ E, (fun _ => (y i).1) * γ • (s · i)) = ∑ i ∈ E, R.act a c ((fun _ => (y i).1) * γ • (s · i)) := by
    induction E using Finset.cons_induction with
    | empty => have z : Joins (Y := Y) a c 0 := ⟨m.1, m.2, fun _ => zero_mem _⟩; exact ⟨z, by simpa using R.add z z⟩
    | cons i E _ ih =>
      have t : Joins a c ((fun _ => (y i).1) * γ • (s · i)) := ⟨m.1, m.2, fun q => Y.all.mul_mem_sub ((joins i).3 q) ((j i).3 q)⟩
      rw [Finset.sum_cons, Finset.sum_cons, R.add t ih.1, ih.2]; exact ⟨⟨m.1, m.2, fun q => add_mem (t.3 q) (ih.1.3 q)⟩, rfl⟩
  beta_reduce
  rw [show p = ∑ i, (fun _ => (y i).1) * γ • (s · i) from (on.fixed fix).symm.trans (funext fun q => by simp [← eq q, Finset.smul_sum, smul_mul', Yoneda.smul_center]),
    (sum _).2, sum_mulVec]
  exact sum_mem_iSup fun i => subset_span ⟨_, ⟨joins i, (far.apply i).mono (Set.union_subset (Set.inter_subset_left.trans sub) off)⟩, rfl⟩

theorem swept_le (off : .range J ⊆ Uᶜ) (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex g.1) {n : ℕ} (k : Grand.Limit.IsConvex (b - a - (n + d) • g).1) :
    (n + 1) * mass (R.swept U x (b + g)) ≤ (n + (d + 1)) * mass (R.swept U x b) := by
  obtain ⟨⟨y, div⟩, b, rfl⟩ : _ ∧ ∃ c, c + n • g = b := ⟨Products.Lat.exists_divides Y q, _, sub_add_cancel ..⟩
  have many (m : ℕ) : Grand.Limit.IsConvex (m • g.1) := (convex P).Convex.nsmul_mem q m
  have row (m : ℕ) : Grand.Limit.IsConvex (b + m • g).1 := conv ((p.add k).add (many (m + d))) (by ext; simp; ring)
  have j (m : ℕ) (i) : Joins (b + m • g) (b + (m + 1) • g) fun _ => (y i).1 := ⟨row _, row _, fun _ => sec_of (div.mem i) (by ext; simp; ring)⟩
  rw [add_assoc, ← succ_nsmul, ← Nat.cast_succ d]
  exact macaulay_rows (fun m i => Mx.lin (R.act (b + m • g) (b + (m + 1) • g) fun _ => y i)) (fun m i l v => by
    change R.act _ _ _ *ᵥ R.act _ _ _ *ᵥ v = R.act _ _ _ *ᵥ R.act _ _ _ *ᵥ v
    rw [mulVec_mulVec, mulVec_mulVec, R.mul (j m l) (j _ i), R.mul (j m i) (j _ l)]; exact congrArg (R.act _ _ · *ᵥ v) (funext fun _ => Subring.mem_center_iff.1 (y l).2 _))
      (fun m => R.swept U x (b + m • g)) (fun m => R.swept_eq x off div (j m) (conv (k.add (many m)) (by ext; simp; ring)) (by module)) n

theorem broad_le {t} {y : Subring.center Y.Ring} (h : Y.IsBroad (c - b).1 t) (off : Lies Uᶜ t) (k : Grand.Limit.IsConvex (c - a).1) (i : Joins b g fun _ => y.1 * t)
    (j : Joins c g fun _ => y.1) : mass ((R.swept U x b).map (Mx.lin (R.act b g fun _ => y.1 * t))) ≤ mass (R.swept U x c) := by
  refine le_trans (Yoneda.mass_mono ?_) ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (Yoneda.mass_map (Mx.lin (R.act c g fun _ => y)) _))
  rw [R.map_swept x i, R.map_swept x j]
  refine span_mono ?_
  rintro _ ⟨p, ⟨m, on⟩, rfl⟩
  obtain ⟨⟨V, v, count, fix⟩, W, w, few, same⟩ := And.intro off on
  exact ⟨(fun _ => t) * p, ⟨⟨m.1, j.1, fun q => Transport.Seeds.broad_mul h k (by simp) (m.3 q)⟩,
    _, Set.union_subset v w, count.union few, fun g e => funext fun q => (smul_mul' g t (p q)).trans (congrArg₂ _ (fix g (e · <| .inl ·)) (congrFun (same g (e · <| .inr ·)) q))⟩,
    by beta_reduce; rw [← mul_assoc]; rfl⟩

end Inner
end FormsAsCovers.Summit.Prime
