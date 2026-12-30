import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FlatProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseLimit

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Diagonal
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts Serves late ev od)
open QuaternionForms (Rk Gauge move moveHom lies_move)
open scoped ENNReal
variable {P I K k Ω : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} [OpField K] [OpField k] [Consts K X.self.Fn] (S : I → Pairing X) [∀ i, Consts k (S i).Φ]
  {R N N' : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)]
  [∀ q, AddCommGroup (N' q)] [∀ q, Module (R q) (N' q)] [∀ q, Module (S q.1).Φ (N' q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N' q)] (T : Limit R) (𝓔 : Set (P → ℝ))
local notation "𝔽" => X.self.Fn

def fractions (i : I) : Set (S i).Φ := {φ | ∃ E ∈ 𝓔, ∃ σ ∈ (S i).wide E, IsUnit σ ∧ σ * φ ∈ (S i).wide E}

def spreadOff (V : Set Site) (E : P → ℝ) (q : I × ℕ) (U : Submodule (R q) (N q)) : Submodule (R q) (N q) :=
  span _ {v | ∃ φ ∈ (S q.1).wide E, Lies Vᶜ φ ∧ ∃ ξ ∈ U, φ • ξ = v}

variable (k) in
structure IsBased (V : Set Site) (U : ∀ q, Submodule (R q) (N q)) : Prop where
  full (q) {c : k} : Lies Vᶜ c → ∀ ξ ∈ U q, emb k (S q.1).Φ c • ξ ∈ U q
  near (i) : ∀ E ∈ 𝓔, ulim late (fun n => T.ℓ (i, n) (spreadOff S V E _ (U _)) (U _)) = 0

variable {S T 𝓔} {V : Set Site} {U U' : ∀ q, Submodule (R q) (N q)}

theorem HasRoom.exists_off {α β : Type} [MulAction Sym α] [MulAction Sym β] [Nominal β] {a : α} (b : β) : HasRoom V → Lies Vᶜ a → ∃ g : Sym, g • a = a ∧ Lies Vᶜ (g • b) := by
  rintro ⟨J, room⟩ ⟨F, out, cF, fix⟩
  obtain ⟨W, -, cW, lies⟩ := (Nominal.lies b).exists_countable
  obtain ⟨g, still, into⟩ := GaussianFoundations.Limit.exists_into cF cW (infinite_diff J cF)
  exact ⟨g, fix g still, (lies_image g lies).mono (into.trans (Set.union_subset (Set.inter_subset_right.trans out) (Set.range_subset_iff.2 room)))⟩

namespace IsBased
variable (h : IsBased k S T 𝓔 V U)
include h

theorem mono {V'} (l : V ⊆ V') : IsBased k S T 𝓔 V' U := ⟨fun q _ off => h.full q (off.mono (by simpa)), fun i E m => bot_unique ((ultralimit_mono₂ fun _ =>
  Gauge.mono_left _ (span_mono fun _ => Exists.imp fun _ => .imp_right (.imp_left (·.mono (by simpa))))).trans (h.near i E m).le)⟩

theorem sup (h' : IsBased k S T 𝓔 V U') : IsBased k S T 𝓔 V fun q => U q ⊔ U' q := by
  refine ⟨fun q c off ξ m => ?_, fun i E m => null_le (h.near i E m) (h'.near i E m) fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.sup_sup ..)⟩
  · obtain ⟨a, x, b, y, rfl⟩ := mem_sup.1 m; rw [smul_add]; exact add_mem_sup (h.full q off a x) (h'.full q off b y)
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩
  obtain ⟨a, x, b, y, rfl⟩ := mem_sup.1 m; rw [smul_add]; exact add_mem_sup (subset_span ⟨φ, w, off, a, x, rfl⟩) (subset_span ⟨φ, w, off, b, y, rfl⟩)

variable (Ω) in
theorem pi [Fintype Ω] : IsBased k S T 𝓔 V fun q => pi .univ fun _ : Ω => U q := by
  refine ⟨fun q _ off _ m ω i => h.full q off _ (m ω i), fun i E m => bot_unique ((ultralimit_mono₂ fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.pi ..).le).trans
    ((ultralimit_sum ..).trans (Finset.sum_eq_zero fun _ _ => h.near i E m)).le)⟩
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩ ω i; exact subset_span ⟨φ, w, off, _, m ω i, rfl⟩

section
variable {g : ∀ q, N q →ₗ[R q] N' q} (comm : ∀ q (φ : (S q.1).Φ), Lies Vᶜ φ → ∀ ξ, g q (φ • ξ) = φ • g q ξ)
include comm

theorem map : IsBased k S T 𝓔 V fun q => (U q).map (g q) := by
  refine ⟨fun q c off => Set.forall_mem_image.2 fun ξ m => ⟨_, h.full q off ξ m, comm q _ ((OpHom.lies_iff _).2 off) ξ⟩, fun i E m =>
    bot_unique ((ultralimit_mono₂ fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.map_le ..)).trans (h.near i E m).le)⟩
  rintro _ ⟨φ, w, off, _, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, subset_span ⟨φ, w, off, ξ, m, rfl⟩, comm _ φ off ξ⟩

theorem inf_comap {W} (h' : IsBased k S T 𝓔 V W) : IsBased k S T 𝓔 V fun q => U q ⊓ (W q).comap (g q) := by
  refine ⟨fun q c off ξ m => ⟨h.full q off ξ m.1, mem_comap.2 (comm q _ ((OpHom.lies_iff _).2 off) ξ ▸ h'.full q off _ m.2)⟩, fun i E m =>
    null_le (h.near i E m) (h'.near i E m) fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans ((Gauge.inf_inf ..).trans (add_le_add le_rfl (Gauge.comap_le ..)))⟩
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩; exact ⟨subset_span ⟨φ, w, off, ξ, m.1, rfl⟩, subset_span ⟨φ, w, off, _, m.2, (comm _ φ off ξ).symm⟩⟩
end

theorem fraction (room : HasRoom V) {i φ} (copy : ∀ E (g : Sym), ∀ φ ∈ (S i).wide E, g • φ ∈ (S i).wide E) (fin : ulim late (fun n => T.ℓ (i, n) (U _) ⊥) ≠ ∞)
    (m : φ ∈ fractions S 𝓔 i) (off : Lies Vᶜ φ) : ulim late (fun n => T.ℓ (i, n) ((U _).map (Module.toModuleEnd _ (S := (S (i, n).1).Φ) _ φ)) (U _)) = 0 := by
  obtain ⟨E, m, σ, a, unit, b⟩ := m
  obtain ⟨g, fix, lies⟩ := room.exists_off σ off
  replace b := copy E g _ b; rw [smul_mul', fix] at b
  refine bot_unique (le_trans (ultralimit_mono (((tendsto_ultralimit₂ ..).eventually_ne fin).mono fun n fin => ?_)) (null_le (h.near i E m) (h.near i E m) fun _ => le_rfl).le)
  let ρ := Module.toModuleEnd (R (i, n)) (S := (S (i, n).1).Φ) (N (i, n))
  have le {φ} (w : φ ∈ (S i).wide E) (off : Lies Vᶜ φ) : (U (i, n)).map (ρ φ) ≤ spreadOff S V E (i, n) (U _) := by
    rintro _ ⟨ξ, m, rfl⟩; exact subset_span ⟨φ, w, off, ξ, m, rfl⟩
  have eq := (T.ℓ (i, n)).map_eq ((Module.End.isUnit_iff (ρ (g • σ))).1 ((unit.map (MulSemiringAction.toRingHom Sym _ g)).map ρ)).1
  have swap := (T.ℓ (i, n)).swap (X := U _) (Y := (U _).map (ρ (g • σ))) bot_le bot_le
  have len := eq (U _) ⊥
  rw [Submodule.map_bot] at len
  rw [len, ENNReal.add_left_inj fin] at swap
  rw [← eq, ← map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  exact (Gauge.triangle ..).trans (add_le_add (Gauge.mono_left _ (le b (lies_both lies off))) (swap.trans_le (Gauge.mono_left _ (le (copy E g σ a) lies))))
end IsBased

section
variable {β : Type} (T) (𝒯 : β → β → ∀ q : I × ℕ, Set (S q.1).Φ)

def RowsNearlyInterchanged (V : Set Site) (U : β → ∀ q, Submodule (R q) (N q)) : Prop :=
  ∀ a b, ulim T.𝒰 (fun q => T.ℓ q (span _ {v | ∃ φ ∈ 𝒯 a b q, Lies Vᶜ φ ∧ ∃ ξ ∈ U a q, φ • ξ = v}) (U b q)) = 0

namespace RowsNearlyInterchanged
variable {T 𝒯} {U U' : β → ∀ q, Submodule (R q) (N q)}

omit [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)] in
theorem sep {p : Prop} (h : p → RowsNearlyInterchanged T 𝒯 V U) : RowsNearlyInterchanged T (fun a b q => {φ ∈ 𝒯 a b q | p}) V U := by
  by_cases k : p
  · simpa [k] using h k
  · simp [RowsNearlyInterchanged, k]

variable (h : RowsNearlyInterchanged T 𝒯 V U)
include h
omit [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N' q)]

theorem mono {V'} (l : V ⊆ V') : RowsNearlyInterchanged T 𝒯 V' U := fun a b => bot_unique ((ultralimit_mono₂ fun _ =>
  Gauge.mono_left _ (span_mono fun _ => Exists.imp fun _ => .imp_right (.imp_left (·.mono (by simpa))))).trans (h a b).le)

theorem sup (h' : RowsNearlyInterchanged T 𝒯 V U') : RowsNearlyInterchanged T 𝒯 V fun b q => U b q ⊔ U' b q := by
  refine fun a b => null_le (h a b) (h' a b) fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.sup_sup ..)
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩
  obtain ⟨a, x, b, y, rfl⟩ := mem_sup.1 m; rw [smul_add]; exact add_mem_sup (subset_span ⟨φ, w, off, a, x, rfl⟩) (subset_span ⟨φ, w, off, b, y, rfl⟩)

variable (Ω) in
theorem pi [Fintype Ω] : RowsNearlyInterchanged T 𝒯 V fun b q => pi .univ fun _ : Ω => U b q := by
  refine fun a b => bot_unique ((ultralimit_mono₂ fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.pi ..).le).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero fun _ _ => h a b)).le)
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩ ω i; exact subset_span ⟨φ, w, off, _, m ω i, rfl⟩

variable {g : ∀ q, N q →ₗ[R q] N' q} (comm : ∀ q (φ : (S q.1).Φ), Lies Vᶜ φ → ∀ ξ, g q (φ • ξ) = φ • g q ξ)
include comm

theorem map : RowsNearlyInterchanged T 𝒯 V fun b q => (U b q).map (g q) := by
  refine fun a b => bot_unique ((ultralimit_mono₂ fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans (Gauge.map_le ..)).trans (h a b).le)
  rintro _ ⟨φ, w, off, _, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨_, subset_span ⟨φ, w, off, ξ, m, rfl⟩, comm _ φ off ξ⟩

theorem inf_comap {W} (h' : RowsNearlyInterchanged T 𝒯 V W) : RowsNearlyInterchanged T 𝒯 V fun b q => U b q ⊓ (W b q).comap (g q) := by
  refine fun a b => null_le (h a b) (h' a b) fun n => (Gauge.mono_left _ (span_le.2 ?_)).trans ((Gauge.inf_inf ..).trans (add_le_add le_rfl (Gauge.comap_le ..)))
  rintro _ ⟨φ, w, off, ξ, m, rfl⟩; exact ⟨subset_span ⟨φ, w, off, ξ, m.1, rfl⟩, subset_span ⟨φ, w, off, _, m.2, (comm _ φ off ξ).symm⟩⟩
end RowsNearlyInterchanged
end

variable (k S 𝓔) in
structure HasSlopes (reach : I → Set 𝔽 → Prop := fun _ _ => True) : Prop where
  copy (i E) (g : Sym) : ∀ φ ∈ (S i).wide E, g • φ ∈ (S i).wide E
  finite (i) {D} : IsConvex D → Rk ((S i).gen D) ⊥ ≠ ∞
  bases (i) {D ε} : IsConvex D → reach i (Diagonal.secs X D) → 0 < ε → ∃ E ∈ 𝓔, (S i).HasBases k ((S i).wide E) D ε

abbrev placed (V : Set Site) : Set Site := even.trans even '' (even '' (even '' (even '' V)))

theorem hasRoom_even (V : Set Site) : HasRoom (even '' V) := ⟨odd, fun s m => Grand.Variety.disjoint_halves.notMem_of_mem_left (Set.image_subset_range _ _ m) ⟨s, rfl⟩⟩

def Times.IsExact {S : Whole K 𝔽} {R N A : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (τ : Times S R N A) : Prop :=
  ∀ ψ : S.U →ₗ[S.Φᵐᵒᵖ] S.Φ, ∃ val : A →ₗ[R] N, ∀ u ξ, val (τ.mul u ξ) = τ.y (ψ u) ξ

theorem IsBased.isSteady [∀ i, Serves k (S i).Φ] (h : IsBased k S T 𝓔 (placed V) U) (L : ∀ i, Lifted K k (S i)) (slopes : HasSlopes k S 𝓔 (L · |>.reach))
    (fin : T.len U (fun _ => ⊥) ≠ ∞) (each : ∀ i, ulim late (fun n => T.ℓ (i, n) (U _) ⊥) ≠ ∞) {M : I × ℕ → Type} [∀ q, AddCommGroup (M q)] [∀ q, Module (R q) (M q)]
    (τ : ∀ q, Times (L q.1).whole (R q) (N q) (M q)) (exact : ∀ q, (τ q).IsExact) (y : ∀ q (φ : (S q.1).Φ) ξ, (τ q).y φ ξ = φ • ξ) :
    IsSteady (S := (L · |>.whole)) (L · |>.gens) τ T (fractions S 𝓔) V U := by
  have same (q) : (τ q).y = Module.toModuleEnd _ (S := (S q.1).Φ) _ := RingHom.ext fun _ => LinearMap.ext (y q _)
  refine ⟨fin, fun q a off ξ m => y q _ ξ ▸ ?_, fun i φ => by simpa only [same] using h.fraction ((hasRoom_even _).image _) (slopes.copy i) (each i), fun i D ⟨c, reach⟩ => ?_⟩
  · obtain ⟨c, e⟩ := (L q.1).const a
    refine Set.mem_of_eq_of_mem (congrArg (· • ξ) e.symm) (h.full q ((emb k (S q.1).Φ).lies_iff.1 ?_) ξ m)
    rw [e]
    refine ((L q.1).whole.j.comp (L q.1).whole.small).lies_iff.2 (off.mono (Set.compl_subset_compl.2 (Set.image_mono ?_)))
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ ⟨t, e⟩; exact Grand.Variety.disjoint_halves.notMem_of_mem_left ⟨s, rfl⟩ ⟨t, even.injective e⟩
  let A : Set 𝔽 := {s ∈ X.self.secs D | Lies (even '' (even '' (even '' V)))ᶜ s}
  have sub : A ⊆ Diagonal.secs X D := fun _ ⟨⟨_, m, e⟩, _⟩ => e ▸ PartialClassEmbedding.fn_mem m
  have prod (q) : (τ q).prod (L q.1).gens (even '' (even '' (even '' V))) (U q) D = ⨆ u ∈ (S q.1).part A (L q.1).gens, (U q).map ((τ q).mul u) := by
    refine le_antisymm (span_le.2 ?_) (iSup₂_le ?_)
    · rintro _ ⟨s, a, b, u, m, ξ, i, rfl⟩; exact mem_iSup_of_mem _ (mem_iSup_of_mem ⟨s, ⟨a, b⟩, u, m, ((L q.1).eq s u).symm⟩ ⟨ξ, i, rfl⟩)
    · rintro _ ⟨s, ⟨a, b⟩, u, m, rfl⟩ _ ⟨ξ, i, rfl⟩; exact subset_span ⟨s, a, b, u, m, ξ, i, congrArg ((τ q).mul · ξ) ((L q.1).eq s u)⟩
  have rank : Rk ((L i).whole.times (L i).gens (X.self.secs D)) ⊥ = Rk (span (S i).Φᵐᵒᵖ ((S i).part A (L i).gens)) ⊥ := by
    rw [Whole.Rk_times_off (L i).odd (hasRoom_even (even '' (even '' V)))]; exact congrArg (fun A => Rk (span (S i).Φᵐᵒᵖ A) ⊥) (Set.image2_congr fun s _ u _ => (L i).eq s u)
  rw [rank]; refine (congrArg _ (funext fun n => congrArg (T.ℓ (i, n) · ⊥) (prod (i, n)))).trans (le_antisymm ?_ ?_)
  · refine ge_of_tendsto (f := fun ε => (_ + ENNReal.ofReal ε) * _) (x := 𝓝[>] 0) (ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add ENNReal.continuous_ofReal).tendsto' 0 _ (by simp; rfl))) (.inr (each i))) (eventually_nhdsWithin_of_forall fun ε p => ?_)
    obtain ⟨E, m, bases⟩ := slopes.bases i c reach p
    have le : ulim late (fun n => T.ℓ (i, n) (spreadOff S (placed V) E _ (U _)) ⊥) ≤ ulim late fun n => T.ℓ (i, n) (U _) ⊥ :=
      (ultralimit_mono₂ fun n => Gauge.triangle _ _ (U (i, n)) _).trans (by rw [ultralimit_add₂, h.near i E m, zero_add])
    grw [← le, ← ultralimit_const_mul (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (slopes.finite i c) <| Rk.mono_left
      ((span_mono (Set.image2_subset sub (L i).plain.subset_seed)).trans (Rk.le_closure _)), ENNReal.ofReal_ne_top⟩)]
    refine ultralimit_mono₂ fun n => (L (i, n).1).plain.prod_le_of_bases (T.ℓ (i, n)) (hasRoom_even _) (fun _ => And.right) _ bases (slopes.copy i E) sub
      (fun φ u ξ => y (i, n) φ ξ ▸ (τ (i, n)).mul_y φ u ξ) (fun c off ξ m => ?_)
      fun φ w off ξ m => subset_span ⟨φ, w, off, ξ, m, rfl⟩
    refine (mem_comap (f := DistribSMul.toLinearMap (R (i, n)) _ (emb k (S (i, n).1).Φ c))).1 (span_le.2 ?_ m)
    rintro _ ⟨φ, w, l, ξ, m, rfl⟩; exact subset_span ⟨_, (L i).plain.wide c w, lies_both ((OpHom.lies_iff _).2 off) l, ξ, m, mul_smul ..⟩
  exact (congrArg (· * _) ultralimit_const₂).ge.trans ((ultralimit_mul_ultralimit_le fun _ => le_rfl).trans (ultralimit_mono (((tendsto_ultralimit₂ ..).eventually_ne (each i)).mono fun n =>
    (L (i, n).1).plain.le_prod (T.ℓ (i, n)) (hasRoom_even _) (fun _ => And.right) _ (by simpa only [Times.IsExact, y] using exact (i, n)) fun _ => h.full (i, n))))

end FormsAsCovers.Summit.Robustness.Bridge
