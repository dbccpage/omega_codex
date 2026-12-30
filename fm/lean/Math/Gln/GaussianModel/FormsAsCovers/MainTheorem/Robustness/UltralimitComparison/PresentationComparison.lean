import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.DefinableSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.AmbientSum

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Diagonal
open FormsAsCovers.Blur.True (Polarised)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts Serves late ev od)
open QuaternionForms (Rk Gauge move moveHom lies_move)
open scoped ENNReal
variable {P I K k : Type} [Divisors P] {d e : ℕ} [NeZero e] {X : Summit.Model P d} [OpField K] [OpField k] [Consts K X.self.Fn] {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ}
  {Y : Polarised K Unit e} {f : Y.F →ₒ X.self.Fn} (h : Z.Holds f Y.tower Q) {S : I → Pairing X} [∀ i, Consts k (S i).Φ] {R N : I × ℕ → Type} [∀ q, Ring (R q)]
  [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)] {c : LevelIndexing I} {T : Limit R} {Γ}
  (L : Z.Lattices Q c.fst T.𝒰 T.ℓ (onValues S R N) Γ) {𝓔 : Set (P → ℝ)} {t : ℚ}
local notation "𝔽" => X.self.Fn

theorem move_trans {α : Type} [MulAction Sym α] [Nominal α] (J J' : Site ↪ Site) (x : α) : move (J.trans J') x = move J' (move J x) := by
  obtain ⟨W, -, count, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨g, a⟩ := Site.exists_extend count J.injective.injOn
  obtain ⟨γ, b⟩ := Site.exists_extend (count.image J) J'.injective.injOn
  rw [QuaternionForms.move_eq J' (lies_move J l) b, QuaternionForms.move_eq J l a, ← mul_smul]; exact QuaternionForms.move_eq _ l fun s m => (congrArg γ (a s m)).trans (b _ ⟨s, m, rfl⟩)

theorem move_sec {a s} (J) (m : s ∈ (sections Y.Lim).sec a) : move J s ∈ (sections Y.Lim).sec a :=
  (QuaternionForms.exists_move_eq J s).elim fun g e => e ▸ Blur.Image.copy_mem g m

theorem map_le_of_near {Φ Λ M : Type} [OpField Φ] [Consts k Φ] [Serves k Φ] [Ring Λ] [AddCommGroup M] [Module Λ M] (G : Gauge Λ) (ρ : Φ →+* Module.End Λ M) {U W : Submodule Λ M}
    (le : U ≤ W) (full : ∀ c, ∀ ξ ∈ W, ρ (emb k Φ c) ξ ∈ W) (a b : Φ) :
    G (U.map (ρ a)) U ≤ G (W.map (ρ a)) W + G (U.map (ρ b)) U + .ofReal ‖a - b‖ * G W ⊥ + G (U.map (ρ b)) U := by
  have x : G (U.map (ρ (a - b))) W ≤ G (W.map (ρ a)) W + G (U.map (ρ b)) U := by
    refine (G.mono ?_ (sup_le le_rfl le)).trans (G.sup_sup ..)
    rintro _ ⟨ξ, m, rfl⟩; rw [map_sub]; exact sub_mem_sup ⟨ξ, le m, rfl⟩ ⟨ξ, m, rfl⟩
  have y := G.inf_inf (U.map (ρ (a - b))) (ρ (a - b)).range W (ρ (a - b)).range
  rw [inf_of_le_left LinearMap.map_le_range, G.eq_zero (le_refl (LinearMap.range _)), add_zero] at y
  grw [← x, ← y, ← share_le k G ρ full, ← G.triangle, ← G.sup_sup, ← map_add_le, ← map_add, sub_add_cancel, bot_sup_eq]

theorem move_fraction {reach} (slopes : HasSlopes k S 𝓔 reach) {i φ} (J) : φ ∈ fractions S 𝓔 i → move J φ ∈ fractions S 𝓔 i := fun ⟨D, m, σ, a, u, b⟩ =>
  let ⟨g, e⟩ := QuaternionForms.exists_move_eq J φ
  ⟨D, m, _, slopes.copy i D g σ a, u.map (MulSemiringAction.toRingHom Sym _ g), by simpa [e, smul_mul'] using slopes.copy i D g _ b⟩

theorem exists_fractions {𝒰} (runs : c.Runs 𝒰) {reach} (slopes : HasSlopes k S 𝓔 reach) (const : ∀ a, f (emb K Y.F a) = emb K 𝔽 a)
    (dense : ∀ i a, (S i).ι (emb K 𝔽 a) ∈ closure (fractions S 𝓔 i)) {V z} {a : QuaternionForms.consts Y.Lim} (eq : Terms.lim f z = a) (off : Lies (even '' V)ᶜ a.1) :
    ∃ φ : ∀ i, (S i).Φ, (∀ i, φ i ∈ fractions S 𝓔 i ∧ Lies (placed V)ᶜ (φ i)) ∧
      Filter.Tendsto (fun i => ‖move (even.trans even) ((S i).ι (ev (ev (Terms.seq f z (c.term i))))) - φ i‖) 𝒰 (𝓝 0) := by
  obtain ⟨J, range⟩ := (hasRoom_even V).exists_range
  rw [Models.coe_eq, OpHom.lies_iff, ← range] at off
  obtain ⟨ζ, val⟩ := True.exists_eq_move off
  obtain ⟨ζ, rfl⟩ := UltraPower.mk_surjective late ζ
  have zero : UltraPower.mk late (Terms.seq f z - (emb K 𝔽 <| move J <| ζ ·)) = 0 := by
    rw [map_sub, Terms.mk_seq, eq, Models.coe_eq, ← val, Blur.Steady.move_mk, UltraPower.map_mk, UltraPower.map_mk]; simp [const]
  have small := UltraPower.tendsto_rank late (Terms.seq f z - (emb K 𝔽 <| move J <| ζ ·))
  rw [zero, norm_zero] at small
  choose φ mem near using fun i => Metric.mem_closure_iff.1 (dense i (ζ (c.term i))) _ (Nat.one_div_pos_of_nat (n := c.term i))
  replace small := (small.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)).comp runs.term
  rw [add_zero] at small
  refine ⟨fun i => move (even.trans even) (move even (move even (move J (φ i)))), fun i => ⟨move_fraction slopes _ (move_fraction slopes _ (move_fraction slopes _ (move_fraction slopes _ (mem i)))),
    (lies_move _ (lies_move _ (lies_move _ (lies_move J (OpField.lies (φ i)))))).mono ?_⟩, squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) small⟩
  · simp only [Set.subset_compl_iff_disjoint_left, Set.disjoint_image_iff (Function.Embedding.injective _), Set.image_univ, range]; exact disjoint_compl_right
  let ψ : (S i).Φ →+* (S i).Φ := (moveHom (even.trans even)).comp (ev.comp ev)
  rw [Grand.Variety.map_ev, Grand.Variety.map_ev]
  change ‖ψ _ - ψ _‖ ≤ ‖Terms.seq f z (c.term i) - emb K 𝔽 (move J (ζ (c.term i)))‖ + _
  rw [← map_sub, Grand.Variety.norm_hom]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((S i).ι (emb K 𝔽 (move J (ζ (c.term i))))) _).trans (add_le_add (by rw [← map_sub, OpHom.rank_map]) ?_)
  rw [True.hom_move, True.hom_move, ← QuaternionForms.moveHom_apply, ← QuaternionForms.moveHom_apply, ← map_sub, Grand.Variety.norm_hom, ← dist_eq_norm]; exact (near i).le

theorem IsBased.holds [∀ i, Serves k (S i).Φ] {V U} (b : IsBased k S T 𝓔 (placed V) U) (le : ∀ q, U q ≤ c.fst.row Q Γ t q) (row : IsBased k S T 𝓔 ∅ (c.fst.row Q Γ t))
    (each : ∀ i, ulim late (fun n => T.ℓ (i, n) (c.fst.row Q Γ t _) ⊥) ≠ ∞) (nested : T.IsNested) {reach} (slopes : HasSlopes k S 𝓔 reach) (const : ∀ a, f (emb K Y.F a) = emb K 𝔽 a)
    (dense : ∀ i a, (S i).ι (emb K 𝔽 a) ∈ closure (fractions S 𝓔 i)) (a : QuaternionForms.consts Y.Lim) (off : Lies (even '' V)ᶜ a.1) : (L.ambient h).Holds (L.action.sub U) a := by
  obtain ⟨z, good, eq⟩ := h.exists_good (a := 0) (s := a) (by simpa [sections] using Blur.const_mem a.2)
  obtain ⟨φ, mem, null⟩ := exists_fractions (c := c) (𝒰 := T.𝒰.map Prod.fst) ⟨L.runs.1, L.runs.2⟩ slopes const dense eq off
  let ρ (q : I × ℕ) := Module.toModuleEnd (R q) (S := (S q.1).Φ) (N q)
  have inner (i) : ulim late (fun n => T.ℓ (i, n) ((U (i, n)).map (ρ (i, n) (φ i))) (U (i, n))) = 0 :=
    b.fraction ((hasRoom_even _).image _) (slopes.copy i) (ne_top_of_le_ne_top (each i) (ultralimit_mono₂ fun n => (T.ℓ (i, n)).mono_left (le (i, n)))) (mem i).1 (mem i).2
  have tame : T.len (fun q => (U q).map (ρ q (φ q.1))) U = 0 := by simp only [Limit.len, nested.ulim, inner, ultralimit_const₂]
  have keeps := good.2 L t
  have share := ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (null.comp Filter.tendsto_map)) (.inr (L.finite t)) (tendsto_ultralimit₂ ..) (by simp))
  rw [zero_add] at keeps; rw [ENNReal.ofReal_zero, zero_mul] at share
  rw [Ambient.Holds, ← eq, L.ambient_act]
  exact L.action.map_sub_le (null_le (null_le (null_le keeps tame fun _ => le_rfl) share fun _ => le_rfl) tame fun q =>
    map_le_of_near (T.ℓ q) (ρ q) (le q) (fun a => row.full q ((OpField.lies a).mono (by simp))) _ (φ q.1))

abbrev sharedSites : Set Site := .range (even.trans odd)

theorem unshared_eq : Layer.unshared = (even '' sharedSites)ᶜ := congrArg _ (Set.range_comp even (even.trans odd))

variable {β Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Γ : β → (P → ℝ) → ∀ q, Submodule (R q) (N q)} (L : ∀ b, Z.Lattices Q c.fst T.𝒰 T.ℓ (onValues S R N) (Γ b))
  (𝒮 : β → β → ∀ q : I × ℕ, Set (S q.1).Φ) (𝒯 : Set (β → ∀ q, Submodule (R q) (N q)))

variable (S) in
inductive Formed : ∀ Ω : Type, (β → ∀ q, Submodule (R q) (Ω → N q)) → Prop
  | pi (Ω : Type) [Fintype Ω] {U} : U ∈ 𝒯 → Formed Ω fun b q => Submodule.pi .univ fun _ => U b q
  | sup {Ω U W} : Formed Ω U → Formed Ω W → Formed Ω fun b q => U b q ⊔ W b q
  | inf {Ω U W} : Formed Ω U → Formed Ω W → Formed Ω fun b q => U b q ⊓ W b q
  | map {Ω Ω' : Type} [Fintype Ω] {U} (z : I × ℕ → Ω' → Ω → 𝔽) : Formed Ω U →
    Formed Ω' fun b q => (U b q).map (mat fun i j => onValues S R N q (move ((even.trans odd).trans even) (z q i j)))
  | inf_comap {Ω Ω' : Type} [Fintype Ω] {U W} (z : I × ℕ → Ω' → Ω → 𝔽) : Formed Ω U → Formed Ω' W →
    Formed Ω fun b q => U b q ⊓ (W b q).comap (mat fun i j => onValues S R N q (move ((even.trans odd).trans even) (z q i j)))

variable {𝒯} in
omit [Fintype Ω] in
theorem Formed.conveyed {U 𝒮} (k : Formed S 𝒯 Ω U) (base : ∀ U ∈ 𝒯, RowsNearlyInterchanged T 𝒮 (S := S) (placed sharedSites) U) : RowsNearlyInterchanged T 𝒮 (placed sharedSites) U := by
  have on := (Set.range_comp even (even.trans odd)).le
  induction k with
  | pi Ω m => exact (base _ m).pi Ω
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf_comap (g := fun _ => .id) (fun _ _ _ _ => rfl) b
  | map z _ a => exact a.map fun q => mat_comm (J := (even.trans odd).trans even) on (z q) q
  | inf_comap z _ _ a b => exact a.inf_comap (fun q => mat_comm (J := (even.trans odd).trans even) on (z q) q) b

def Carried {N : I × ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] (U : β → ∀ q, Submodule (R q) (N q)) : Prop :=
  ∀ ⦃a b q φ⦄, φ ∈ 𝒮 a b q → Lies ∅ φ → ∀ ξ ∈ U a q, φ • ξ ∈ U b q

variable (k 𝓔) in
def IsTrue (t : ℚ) (A : ∀ b, Submodule (∀ q, R q) (Ω → (L b).action.Far)) : Prop := ∃ U, (Carried 𝒮 U ∧ Formed S 𝒯 Ω U) ∧
  ∀ b, Stands k (L b) 𝓔 sharedSites t (U b) (A b)

variable (k 𝓔) in
abbrev IsPart (t : ℚ) (U : ∀ b, Submodule (∀ q, R q) (L b).action.Far) : Prop := IsTrue k 𝓔 L 𝒮 𝒯 t fun b => pi .univ fun _ : Fin 1 => U b

variable {L 𝒮 𝒯} {a : ℚ} {A B : ∀ b, Submodule (∀ q, R q) (Ω → (L b).action.Far)}

theorem Carried.isTrue {U : β → ∀ q, Submodule (R q) (N q)} (carried : Carried 𝒮 U) (given : U ∈ 𝒯)
    (based : ∀ b, IsBased k S T 𝓔 (placed sharedSites) (U b))
    (le : ∀ b q, U b q ≤ c.fst.row Q (Γ b) t q) : IsTrue k 𝓔 L 𝒮 𝒯 t fun b => pi .univ fun _ : Ω => (L b).action.sub (U b) :=
  ⟨fun b q => pi .univ fun _ => U b q, ⟨fun _ _ _ _ m l _ k i j => carried m l _ (k i j), .pi _ given⟩, fun b => (based b).stands (le b)⟩

theorem IsTrue.congr (e : ∀ b, B b = A b) (true : IsTrue k 𝓔 L 𝒮 𝒯 t A) : IsTrue k 𝓔 L 𝒮 𝒯 t B := funext e ▸ true

theorem IsTrue.sup : IsTrue k 𝓔 L 𝒮 𝒯 t A → IsTrue k 𝓔 L 𝒮 𝒯 t B → IsTrue k 𝓔 L 𝒮 𝒯 t fun b => A b ⊔ B b := fun ⟨U, ⟨u, r⟩, x⟩ ⟨W, ⟨w, s⟩, y⟩ =>
  ⟨fun b q => U b q ⊔ W b q, ⟨fun _ _ _ _ m l _ k => by obtain ⟨_, i, _, j, rfl⟩ := mem_sup.1 k; rw [smul_add]; exact add_mem_sup (u m l _ i) (w m l _ j), r.sup s⟩,
    fun b => (x b).sup (y b)⟩

theorem shared_eq (s : Y.Lim) : ev (od (ev s)) = move ((even.trans odd).trans even) s := by rw [move_trans, move_trans]; rfl

set_option maxHeartbeats 600000 in
theorem IsTrue.inf_comap {u : Ω' → Ω → Y.Lim} {B} (mem : ∀ i j, u i j ∈ (sections Y.Lim).sec a) : IsTrue k 𝓔 L 𝒮 𝒯 t A → IsTrue k 𝓔 L 𝒮 𝒯 (a + t) B →
    IsTrue k 𝓔 L 𝒮 𝒯 t fun b => A b ⊓ (B b).comap (mat fun i j => ((L b).ambient h).act (ev (od (ev (u i j))))) := fun ⟨U, ⟨u, r⟩, x⟩ ⟨W, ⟨w, s⟩, y⟩ => by
  choose z good eq using fun i j => h.exists_good (mem i j)
  have comm (q : I × ℕ) := mat_comm (S := S) (R := R) (N := N) (J := (even.trans odd).trans even) (Set.range_comp even (even.trans odd)).le (fun i j => Terms.seq f (z i j) (c.term q.1)) q
  simp only [shared_eq, ← eq]
  refine ⟨_, ⟨?_, r.inf_comap (fun q i j => Terms.seq f (z i j) (c.term q.1)) s⟩, fun b => (x b).inf_comap comm (((L b).mat_terms h _ good).1 t) ((L b).mat_terms h _ good).2 (y b)⟩
  exact fun _ _ q φ m l ξ k => ⟨u m l ξ k.1, mem_comap.2 (Set.mem_of_eq_of_mem (comm q φ (l.mono bot_le) ξ) (w m l _ k.2))⟩

variable (rows : ∀ b t, IsBased k S T 𝓔 ∅ (c.fst.row Q (Γ b) t)) (carried : ∀ t, Carried 𝒮 fun b => c.fst.row Q (Γ b) t)
  (given : ∀ t, (fun b => c.fst.row Q (Γ b) t) ∈ 𝒯)
include rows carried given

set_option maxHeartbeats 600000 in
theorem IsTrue.map {u : Ω' → Ω → Y.Lim} (mem : ∀ i j, u i j ∈ (sections Y.Lim).sec a) : IsTrue k 𝓔 L 𝒮 𝒯 (t - a) A →
    IsTrue k 𝓔 L 𝒮 𝒯 t fun b => (A b).map (mat fun i j => ((L b).ambient h).act (ev (od (ev (u i j))))) := fun ⟨U, ⟨u, r⟩, x⟩ => by
  choose z good eq using fun i j => h.exists_good (mem i j)
  have comm (q : I × ℕ) := mat_comm (S := S) (R := R) (N := N) (J := (even.trans odd).trans even) (Set.range_comp even (even.trans odd)).le (fun i j => Terms.seq f (z i j) (c.term q.1)) q
  simp only [shared_eq, ← eq]
  refine ⟨_, ⟨?_, ?_⟩, fun b => (x b).map comm (by simpa only [add_sub_cancel] using ((L b).mat_terms h _ good).1 (t - a)) ((L b).mat_terms h _ good).2 ((rows b t).mono bot_le)⟩
  · rintro _ _ q φ m l _ ⟨⟨ξ, k, rfl⟩, top⟩; exact ⟨⟨_, u m l ξ k, comm q φ (l.mono bot_le) ξ⟩, fun i j => carried t m l _ (top i j)⟩
  exact (r.map fun q i j => Terms.seq f (z i j) (c.term q.1)).inf (.pi _ (given t))

variable {n l : ℕ} {C : Scheme Y.Lim n l} {τ : ℚ} (J : ∀ b, C.Input ((L b).ambient h) τ) {𝓓 : Finset ℚ}

set_option maxHeartbeats 800000 in
theorem line_isTrue [Nonempty β] (z : ∀ j t, IsPart k 𝓔 L 𝒮 𝒯 t (J · |>.Z j t)) (rel : ∀ t ∈ 𝓓, IsPart k 𝓔 L 𝒮 𝒯 t (J · |>.Rel t)) (top : ∀ i, C.row.p i ∈ (sections Y.Lim).sec (τ + C.w))
    (lifts : ∀ t ∈ 𝓓, ∀ i, (C.lifts t).p i ∈ (sections Y.Lim).sec (t - C.ω + C.w)) (i : Scheme.Index n 𝓓) (m : ℕ) :
    IsTrue k 𝓔 L 𝒮 𝒯 C.ω fun b => ((J b).line i).U.map (.pi (padded (.proj ·) : Fin m → _)) := by
  have row (Ω : Type) [Fintype Ω] (t) : IsTrue k 𝓔 L 𝒮 𝒯 t fun b => pi .univ fun _ : Ω => ((L b).ambient h).Γ t := (carried t).isTrue (given t) (rows · t |>.mono bot_le) fun _ _ => le_rfl
  have pad {l} {A : ∀ b, Submodule (∀ q, R q) (Fin l → (L b).action.Far)} (true : IsTrue k 𝓔 L 𝒮 𝒯 C.ω A) :
      IsTrue k 𝓔 L 𝒮 𝒯 C.ω fun b => (A b).map (.pi (padded (.proj ·) : Fin m → _)) := by
    refine (IsTrue.map h rows carried given (a := 0) (A := A) (u := fun (a : Fin m) (b : Fin l) => if a.1 = b then 1 else 0) (fun _ _ => by split_ifs; exacts [Graded.one_mem _, zero_mem _])
      (by rwa [sub_zero])).congr fun b => congrArg (map · _) (LinearMap.ext fun ξ => funext fun a => ?_)
    simp only [mat_apply, apply_ite, map_one, map_zero, LinearMap.pi_apply, padded]
    split_ifs with lt
    · rw [Fintype.sum_eq_single ⟨a, lt⟩ fun b ne => by rw [if_neg (ne <| Fin.ext ·.symm)]; rfl, if_pos rfl]; rfl
    · exact (Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega)]; rfl).symm
  have column {Ω : Type} [Fintype Ω] {a} {u : Ω → Y.Lim} (mem : ∀ i, u i ∈ (sections Y.Lim).sec a) :
      IsTrue k 𝓔 L 𝒮 𝒯 C.ω fun b => (((L b).ambient h).Γ (C.ω - a)).map (.pi fun i => ((L b).ambient h).act (ev (od (ev (u i))))) :=
    ((row _ _).map h rows carried given fun i (_ : Unit) => mem i).congr fun _ => by
      apply le_antisymm <;> rintro _ ⟨ξ, m, rfl⟩
      exacts [⟨fun _ => ξ, fun _ _ => m, funext (by simp)⟩, ⟨ξ (), m () trivial, funext (by simp)⟩]
  have values {l} (r : ProportionalRows Y.Lim l) {U t} (true : IsPart k 𝓔 L 𝒮 𝒯 t U) (mem : ∀ i, r.p i ∈ (sections Y.Lim).sec (t - C.ω + C.w)) (den : r.σ ∈ (sections Y.Lim).sec C.w) :
      IsTrue k 𝓔 L 𝒮 𝒯 C.ω fun b => C.values ((L b).ambient h) r (U b) := by
    refine (((row (Fin l) (C.ω - C.w)).inf_comap h (B := fun b => pi .univ fun _ => U b) (a := t - C.ω + C.w) (fun (_ : Fin 1) i => move_sec even (mem i))
      (by rwa [sub_add, sub_add_cancel])).map h rows carried given (a := C.w) (u := fun i j => if i = j then ev r.σ else 0)
        fun _ _ => by split_ifs; exacts [move_sec _ den, zero_mem _]).congr fun _ => congrArg₂ Submodule.map ?_ ?_
    · refine LinearMap.ext fun ξ => funext fun i => ((mat_apply ..).trans ((Fintype.sum_eq_single i fun j ne => ?_).trans ?_)).symm
      exacts [by simp only [ne.symm, ↓reduceIte, map_zero]; rfl, by simp only [↓reduceIte]; rfl]
    · ext ξ; simp [Ambient.row, ev, od, shared]
  obtain r | j | j | t | _ := i
  · exact pad (column (C.eqs.mem' r))
  · exact pad (z j _)
  · exact pad (values _ (z j _) (by simpa) (J (Classical.arbitrary β)).den.1)
  · exact pad (values _ (rel _ t.2) (lifts _ t.2) ((J (Classical.arbitrary β)).den.2 _))
  have one {b} (U : Submodule (∀ q, R q) (L b).action.Far) : (pi .univ fun _ : Fin 1 => U) = U.map (.pi fun _ => .id) :=
    le_antisymm (fun ξ m => ⟨_, m 0 trivial, funext fun i => congrArg ξ (Subsingleton.elim ..)⟩) (map_le_iff_le_comap.2 fun _ m _ _ => m)
  suffices IsPart k 𝓔 L 𝒮 𝒯 C.ω (C.few.sup fun s b => ((L b).ambient h).im (shared s) (((L b).ambient h).Γ C.e)) from
    pad (A := fun b => pi .univ fun _ : Fin 1 => C.gens ((L b).ambient h)) (this.congr fun _ => by rw [Finset.sup_apply, Finset.sup_eq_iSup]; rfl)
  refine Finset.sup_induction ((column (a := 0) (u := 0) fun _ => zero_mem _).congr (by simp [LinearMap.pi_zero]))
    (fun _ a _ b => (a.sup b).congr fun _ => by simp only [one, Pi.sup_apply, Submodule.map_sup]) fun s m => (column fun _ => move_sec even ((J (Classical.arbitrary β)).few s m)).congr fun _ => ?_
  rw [one, ← map_comp, sub_sub_cancel]; rfl

set_option maxHeartbeats 800000 in
theorem exists_onto [∀ i, Serves k (S i).Φ] (F : ∀ i, Lifted K k (S i)) (slopes : HasSlopes k S 𝓔 (F · |>.reach)) (const : ∀ a, f (emb K Y.F a) = emb K 𝔽 a)
    (each : ∀ b i, ulim late (fun n => T.ℓ (i, n) (c.fst.row Q (Γ b) t _) ⊥) ≠ ∞) (V : ∀ b, ((L b).ambient h).Values t) {W : β → _} (based : ∀ b, IsBased k S T 𝓔 ∅ (W b))
    (le : ∀ b q, W b q ≤ c.fst.row Q (Γ b) t q) (ker : ∀ b, (V b).ker = (L b).action.sub (W b)) (r : ∀ b, Fin n → ((L b).ambient h).Line t)
    (true : ∀ i, IsTrue k 𝓔 L 𝒮 𝒯 t fun b => (r b i).U.map (.pi (padded (.proj ·) : Fin n → _))) :
    ∃ C : ∀ b, Realises (S := (F · |>.whole)) c (F · |>.gens) (fractions S 𝓔) (fun q => (F q.1).times (R q) (N q)) T (((((L b).ambient h).whole t).joint (r b)).side false) (V b).map.ker,
      (∀ i, (Carried 𝒮 (C · |>.U i) ∧ Formed S 𝒯 _ (C · |>.U i)) ∧ ∀ b, IsBased k S T 𝓔 (placed sharedSites) ((C b).U i)) ∧
        ∀ b, (C b).W = c.fst.row Q (Γ b) t ∧ (C b).nil = W b ∧ (C b).V = sharedSites ∧ ∀ ξ, (L b).action.far ((C b).ι ξ) = ξ.1 := by
  choose U u stands using true
  have key (b) := exists_realises h (L := L b) (V := sharedSites) F slopes const (rows b t) (each b) (based b) (le b) (ker b ▸ fun a m => (V b).holds_ker ⟨a, m⟩)
    (((((L b).ambient h).whole t).joint (r b)).side false) (.refl ..) (fun _ _ => rfl) (fun i => (stands i b).congr (.of_eq (Ambient.coeffs_whole (r b) i)))
    ((comap_map_eq_of_injective (Submodule.injective_subtype _) (V b).map.ker).symm.trans (congrArg _ (ker b)))
  choose C x y z eq far using key
  refine ⟨C, fun i => ?_, fun b => ⟨x b, y b, z b, far b⟩⟩
  simp only [eq]; exact i.rec ⟨⟨fun _ _ _ _ m l _ k i j => carried t m l _ (k i j), .pi _ (given t)⟩, fun b => ((rows b t).mono bot_le).pi _⟩ fun i => ⟨u i, (stands i · |>.1)⟩

omit rows carried given in
theorem Carried.takes {N : I × ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, Module (S q.1).Φ (N q)] {U : β → ∀ q, Submodule (R q) (N q)} (u : Carried 𝒮 U)
    {q : I × ℕ} {M : Type} [AddCommGroup M] [Module (R q) M] (F : Lifted K k (S q.1)) (τ : Times F.whole (R q) (N q) M) (y : ∀ (φ : (S q.1).Φ) ξ, τ.y φ ξ = φ • ξ) {a b s}
    (fix : ∀ g : Sym, g • s = s) (same : (S q.1).x s = (S q.1).y s) (m : (S q.1).ι s ∈ 𝒮 a b q) : τ.Takes F.gens (U a q) (U b q) s := ⟨fix, fun v i => by
  have l : Lies ∅ ((S q.1).ι s) := (OpHom.lies_iff _).2 (.of_fixed fix)
  rintro _ ⟨ξ, j, rfl⟩
  refine ⟨_, u m l ξ j, ?_⟩
  rw [← y, ← τ.mul_y]
  refine congrArg (τ.mul · ξ) (.trans ?_ (F.eq s v).symm)
  rw [same, F.plain.y_smul s v i]; simp [ev, QuaternionForms.move_eq_self even l nofun]⟩

end FormsAsCovers.Summit.Robustness.Bridge
