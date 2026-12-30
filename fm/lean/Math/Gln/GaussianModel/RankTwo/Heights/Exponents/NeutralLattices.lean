import Gln.GaussianModel.RankTwo.Heights.Exponents.Defs
import Gln.GaussianModel.RankTwo.Heights.Exponents.ExponentAtPoint
import Gln.GaussianModel.RankTwo.Heights.Exponents.GeneralSubspace
import Gln.GaussianModel.RankTwo.Heights.ValuesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Basic

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology

theorem avoids_emb {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨S, n, o⟩ => ⟨S, n, σ.toPoint.on o⟩
grind_pattern avoids_emb => Sites.Avoids u (σ X)

scoped macro_rules | `(tactic| sites) => `(tactic| sites using [usr avoids_emb, usr Lies.misses_mul, usr Lies.misses_summands, usr Lies.summands])

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

variable (𝓛) in
structure NeutralLattice where
  T : Set Site
  (N Γ : E.Sub Unit)
  A : (Fun E).Sub Unit
  B : MainLog → 𝓛.Q.P → 𝓛.K.Sub Unit
  rank : ℝ
  countable : T.Countable
  source : 𝓛.neutral N
  neutral : 𝓛.neutral Γ
  le : Γ ≤ N
  on_sites : On T N ∧ On T Γ ∧ On T A ∧ ∀ u z, On T (B u z)
  field : (surface S j).field A
  values (u) : 𝓛.Values u A (B u)
  pos : 0 < rank
  rank_eq (u z) : exc (𝓛.emb u N) (B u z) = rank

theorem mean_excess_of_values {ι : Type} [Finite ι] {A A' : (Fun E).Sub ι} {u B B'} (h : 𝓛.Values u A B) (k : 𝓛.Values u A' B') :
    (𝓛.Q.w fun z => exc (B z) (B' z)) = exc A A' := by simpa using (𝓛.generic_points u).mean_excess₂ h.points k.points

theorem mean_dist {ι : Type} [Finite ι] {A A' : (Fun E).Sub ι} {u B B'} (h : 𝓛.Values u A B) (k : 𝓛.Values u A' B') :
    (𝓛.Q.w fun z => dist (B z) (B' z)) = dist A A' := by simpa using (𝓛.generic_points u).mean_dist h.points k.points

theorem red_sup {ι : Type} [Finite ι] {X Y : E.Sub ι} (x : 𝓛.neutral X) (y : 𝓛.neutral Y) (u) :
    red (𝓛.emb u X ⊔ 𝓛.emb u Y) = red (𝓛.emb u X) ⊔ red (𝓛.emb u Y) := by simpa [𝓛.emb_neutral u x, 𝓛.emb_neutral u y] using 𝓛.red_sup x y

namespace NeutralLattice
variable (σ τ : NeutralLattice 𝓛) (u : MainLog) (z : 𝓛.Q.P) {T : Set Site} {Γ Z : E.Sub Unit} {s : 𝓛.Q.P → ℝ}

def sys : Sys (Fun E) := Maass.sys (Fun.const E σ.N) σ.A

def law : Measure ℝ := Exponents.law (𝓛.emb u σ.N) (𝓛.emb u σ.Γ) (σ.B u z)

theorem emb_le : 𝓛.emb u σ.Γ ≤ 𝓛.emb u σ.N := Lax.mono _ σ.le

instance : IsLaw (σ.law u z) := isLaw (σ.emb_le u) _

theorem excess_emb_pos : 0 < exc (𝓛.emb u σ.N) (σ.B u z) := σ.rank_eq u z ▸ σ.pos

theorem excess_const_eq_rank : exc (Fun.const E σ.N) σ.A = σ.rank := by simp [← mean_excess_of_values (.const _) (σ.values 0), σ.rank_eq]

theorem len_eq (t) : len (lat (𝓛.emb u σ.Γ)) (twist t (lat (𝓛.emb u σ.N)) ⊔ sub (σ.B u z)) = σ.rank * gap (σ.law u z) t :=
  σ.rank_eq u z ▸ len_eq_gap (σ.emb_le u)

@[fun_prop] theorem bdd_gap (b : Bdd s) : Bdd fun z => gap (σ.law u z) (s z) := .of_le (fun _ => gap_nonneg) fun _ => gap_le ..

theorem exists_of_sys {N A} (n : 𝓛.neutral N) (a : (surface S j).field A) (p : 0 < exc (Fun.const E N) A) :
    ∃ σ : NeutralLattice 𝓛, σ.N = N ∧ σ.Γ = N ∧ σ.A = A := by
  obtain ⟨T, t, o, o'⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨f, inj, new⟩ := Site.exists_new ℕ t
  have big : (Set.range f \ T).Infinite := Set.infinite_of_injective_forall_mem inj (by simpa)
  suffices ∀ u, ∃ B, 𝓛.Values u A B ∧ ∀ z, On (T ∪ .range f) (B z) ∧ exc (𝓛.emb u N) (B z) = exc (Fun.const E N) A by
    choose B values h using this
    exact ⟨⟨_, N, N, A, B, _, t.union (Set.countable_range f), n, n, le_rfl, ⟨by sites, by sites, by sites, fun u z => (h u z).1⟩, a, values, p,
      fun u z => (h u z).2⟩, rfl, rfl, rfl⟩
  intro u
  obtain ⟨B, b, h⟩ := 𝓛.exists_values_between u (M := ⊥) (Class.inf _ (const_mem_field S j N) a) (by simp) inf_le_left t big (by sites) (by simp) o
  obtain ⟨D, d, k⟩ := 𝓛.exists_values_on u a o'
  have this (z) : ∃ C, On (T ∪ .range f) C ∧ 𝓛.emb u N ⊓ C = ⊥ ∧ 𝓛.emb u N ⊓ D z ⊔ C = D z := by
    obtain ⟨C, -, -, x, y, -⟩ := (rich_top (Ω := 𝓛.K)).exists_compl_in (X := 𝓛.emb u N) (N := D z) (Nullstellensatz.Constants.le_baseConstantPart trivial) trivial
    obtain ⟨g, fix, into⟩ := Points.exists_perm_into t big C
    have e : perm g (𝓛.emb u N) = 𝓛.emb u N := On.fixed (by sites) fix
    exact ⟨_, into, by simpa [e] using congr(perm g $x), by simpa [e, On.fixed (k z) fix] using congr(perm g $y)⟩
  choose C c zero all using this
  have on_sites (z) : On (T ∪ .range f) (B z ⊔ C z) := Class.sup _ (h z).1 (c z)
  have same {w} (g : (𝓛.sample u).IsGeneric w) (b : (𝓛.sample u).Values w (Fun.map (𝓛.emb u) (Fun.const E N ⊓ A)) B)
      (d : (𝓛.sample u).Values w (Fun.map (𝓛.emb u) A) D) (i : (𝓛.sample u).Values w (Fun.map (𝓛.emb u) (Fun.const E N ⊓ A)) fun z => 𝓛.emb u N ⊓ D z) :
      (𝓛.sample u).Values w (Fun.map (𝓛.emb u) A) fun z => B z ⊔ C z :=
    (g.values_iff d).2 <| le_antisymm ((w.mono fun z => by simpa [all] using dist_sup_sup (B z) (C z) (𝓛.emb u N ⊓ D z) (C z)).trans_eq
      ((g.values_iff i).1 b)) (w.nonneg fun _ => dist_nonneg)
  have i := (Huge.Values.const N).inf d
  refine ⟨_, ⟨.of_on (t.union (Set.countable_range f)) on_sites, same (𝓛.generic_points u) b.points d.points i.points,
    same (𝓛.generic_gauss u) b.gauss d.gauss i.gauss⟩, fun z => ⟨on_sites z, ?_⟩⟩
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm, sup_inf_assoc_of_le _ (h z).2.2.1, inf_comm, zero]; simp [(h z).2.2.2]

@[simps] def scalar (c : T.Countable) (n : 𝓛.neutral Γ) (g : On T Γ) (o : On T Z) (r : rk Z < 1) : NeutralLattice 𝓛 :=
  ⟨T, ⊤, Γ, Fun.const E Z, fun u _ => 𝓛.emb u Z, 1 - rk Z, c, Class.top _, n, le_top, ⟨by simp, g, by sites, by sites⟩, by simp, fun _ => .const _,
    by linarith, fun _ _ => by simp [exc]⟩

@[simps] def withSub (c : T.Countable) (n : 𝓛.neutral Γ) (l : Γ ≤ σ.N) (o : On (σ.T ∪ T) Γ) : NeutralLattice 𝓛 :=
  { σ with T := σ.T ∪ T, Γ, countable := σ.countable.union c, neutral := n, le := l
           on_sites := ⟨On.inl σ.on_sites.1, o, On.inl σ.on_sites.2.2.1, fun u z => On.inl (σ.on_sites.2.2.2 u z)⟩ }

@[simps] def mul (d : Disjoint σ.T τ.T) : NeutralLattice 𝓛 := by
  clear u
  refine ⟨σ.T ∪ τ.T, σ.N ⊓ τ.N, σ.Γ ⊓ τ.Γ, σ.A ⊔ τ.A, fun u z => σ.B u z ⊔ τ.B u z, σ.rank * τ.rank, σ.countable.union τ.countable,
    Class.inf _ σ.source τ.source, Class.inf _ σ.neutral τ.neutral, inf_le_inf σ.le τ.le, ?_, Class.sup _ σ.field τ.field,
    fun u => (σ.values u).sup (τ.values u), mul_pos σ.pos τ.pos, fun u z => ?_⟩ <;> have ⟨_, _, _, b⟩ := σ.on_sites <;> have ⟨_, _, _, b'⟩ := τ.on_sites
  · exact ⟨by sites, by sites, by sites, fun u z => by sites [b u z, b' u z]⟩
  · have := b u z; have := b' u z
    rw [Hom.map_inf, excess_mul_of_indep, σ.rank_eq, τ.rank_eq]

variable {σ τ}

theorem sys_mul (d : Disjoint σ.T τ.T) : (σ.mul τ d).sys = σ.sys * τ.sys := by
  have ⟨_, _, _, _⟩ := σ.on_sites; have ⟨_, _, _, _⟩ := τ.on_sites
  simpa [sys] using (Maass.sys_mul (S := σ.T) (by sites) (by sites) (by sites) (by sites)).symm

theorem law_mul (d : Disjoint σ.T τ.T) (u z) : (σ.mul τ d).law u z = σ.law u z ∗ τ.law u z := by
  have ⟨_, _, _, b⟩ := σ.on_sites; have ⟨_, _, _, b'⟩ := τ.on_sites; have := b' u z
  simpa [law] using Exponents.law_mul (by sites) (by sites) (b u z) (by sites) (by sites) (by sites) (σ.emb_le u) (τ.emb_le u)

variable (σ) in
theorem exists_off (c : T.Countable) :
    ∃ τ : NeutralLattice 𝓛, Disjoint T τ.T ∧ τ.sys = σ.sys ∧ τ.law = σ.law ∧ τ.rank = σ.rank ∧ rk τ.Γ = rk σ.Γ := by
  obtain ⟨p, d⟩ := Site.exists_disjoint σ.countable c
  refine ⟨⟨p '' σ.T, perm p σ.N, perm p σ.Γ, perm p σ.A, fun u z => perm p (σ.B u z), σ.rank, σ.countable.image _, 𝓛.neutral.perm_mem _ σ.source,
    𝓛.neutral.perm_mem _ σ.neutral, Lax.mono _ σ.le, by simpa only [on_image_perm] using σ.on_sites, SubField.perm_mem _ _ σ.field,
    fun u => (σ.values u).perm p, σ.pos, by simpa [SitedFieldEmbedding.map_perm] using σ.rank_eq⟩, d, ?_, ?_, rfl, by simp⟩
  · simp [sys, SitedFieldEmbedding.map_perm]
  · ext u z : 2; simp [law, SitedFieldEmbedding.map_perm]

theorem _root_.RankTwoForms.Heights.Exponents.abs_len_sub_le {K : Lin} [Tensor K] [ValuedField K] {N Γ : K.Sub Unit} {t} (l : Γ ≤ N) (p : 0 < t) (B B') :
    |len (lat Γ) (twist t (lat N) ⊔ sub B) - len (lat Γ) (twist t (lat N) ⊔ sub B')| ≤ t * dist B B' := by
  have h (B B') : len (lat Γ) (twist t (lat N) ⊔ sub B) - len (lat Γ) (twist t (lat N) ⊔ sub B') ≤ t * dist B' B := by
    have := excMod_le_add Γ (N ⊓ B) Γ (N ⊓ B') p
    rw [← div_le_iff₀' p, sub_div, len_eq_gap l, len_eq_gap l, ← excMod_eq_gap l p, ← excMod_eq_gap l p]
    linarith [excess_self₃ Γ, excess_self₃ N, excess_inf_inf N B' N B, excess_le_dist₂ B' B]
  exact abs_sub_le_iff.2 ⟨dist_comm B B' ▸ h .., h ..⟩

variable (σ) in
theorem continuous_mean {f : ℝ → ℝ} {C t} (h : LipschitzWith C f) (p : 0 < t) : Continuous fun u => 𝓛.Q.w fun z => f (gap (σ.law u z) t) := by
  refine continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun v => ?_)
    (by simpa using (𝓛.tendsto_dist σ.field σ.values u).const_mul (C * (t / σ.rank))))
  have b (u) := (σ.bdd_gap u (.const t)).map h.continuous
  refine (𝓛.Q.w.abs_sub_le (b v) (b u)).trans ((𝓛.Q.w.mono (fun z => ?_) ((b v).sub (b u)).abs).trans_eq (𝓛.Q.w.const_mul ..))
  have a := abs_len_sub_le (σ.emb_le u) p (σ.B v z) (σ.B u z); have e := σ.len_eq v z t
  rw [𝓛.emb_neutral v σ.neutral, 𝓛.emb_neutral v σ.source, ← 𝓛.emb_neutral u σ.neutral, ← 𝓛.emb_neutral u σ.source] at e
  rw [e, len_eq, ← mul_sub, abs_mul, abs_of_pos σ.pos, ← le_div_iff₀' σ.pos] at a
  exact (h.dist_le_mul_of_le a).trans_eq (by ring)

end NeutralLattice
end RankTwoForms.Heights.Exponents
