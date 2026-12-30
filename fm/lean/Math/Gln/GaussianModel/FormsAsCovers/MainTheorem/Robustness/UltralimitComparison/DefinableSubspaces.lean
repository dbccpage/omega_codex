import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.BasePreservedSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule Diagonal
open FormsAsCovers.Blur.True (Polarised)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts Serves late ev od)
open QuaternionForms (Rk Gauge move moveHom lies_move)
open scoped ENNReal
variable {P I K k Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Divisors P] {d e n : ℕ} [NeZero e] {X : Summit.Model P d} [OpField K] {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ}
  {Y : Polarised K Unit e} {f : Y.F →ₒ X.self.Fn} (h : Z.Holds f Y.tower Q)
local notation "𝔽" => X.self.Fn

def mat {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (u : Ω' → Ω → Module.End Λ M) : (Ω → M) →ₗ[Λ] Ω' → M := .pi fun a => ∑ b, u a b ∘ₗ .proj b

omit [Fintype Ω'] in
@[simp] theorem mat_apply {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (u : Ω' → Ω → Module.End Λ M) (ξ a) : mat u ξ a = ∑ b, u a b (ξ b) := by simp [mat]

section
variable {c : LevelIndexing I} {R A : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] {T : Limit R} {act : ∀ q, X.self.Fn →+* Module.End (R q) (A q)} {Γ}
  (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ)

theorem Widths.Lattices.mat_terms (J : Site ↪ Site) {a} {z : Ω' → Ω → Terms f} (good : ∀ i j, z i j ∈ (Terms.good Z Q f).sec a) :
    letI g q := mat fun i j => act q (QuaternionForms.move J (Terms.seq f (z i j) (c.term q)))
    (∀ t, T.len (fun q => (pi .univ fun _ => c.row Q Γ t q).map (g q)) (fun q => pi .univ fun _ => c.row Q Γ (a + t) q) = 0) ∧
      ∀ U, (L.action.subs U).map (mat fun i j => (L.ambient h).act (QuaternionForms.move J (Terms.lim f (z i j)))) = L.action.subs fun q => (U q).map (g q) := by
  refine ⟨fun t => ?_, fun U => ?_⟩
  · rw [← T.len_lim, T.lim_map, ← T.G.map_eq T.cols_injective, T.cols_pi]
    refine T.G.zero_trans (T.G.eq_zero (Y := pi .univ fun _ => T.G.closure (T.lim (c.row Q Γ (a + t)))) ?_) (by simp)
    rintro _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩ i -
    exact Set.mem_of_eq_of_mem ((congrArg T.cls (funext fun q => by simp)).trans (map_sum T.cls (fun j q => act q (QuaternionForms.move J (Terms.seq f (z i j) (c.term q))) (v q j)) .univ))
      (Submodule.sum_mem _ fun j _ => T.G.le_closure_iff.2 ((T.len_lim ..).trans ((good i j).2 (L.move J) t)) (mem_map_of_mem fun q => ⟨_, m q j trivial, rfl⟩))
  simp only [Action.subs, T.lim_map, ← map_comp]
  refine congrArg (map · _) (LinearMap.ext (T.cls_surjective.forall.2 fun v => funext fun i => ?_))
  have e (j ξ) : (L.ambient h).act (QuaternionForms.move J (Terms.lim f (z i j))) (L.action.far ξ) = L.action.far (T.map (fun q => act q (QuaternionForms.move J (Terms.seq f (z i j) (c.term q)))) ξ) :=
    .trans (congrArg (L.action.hom · _) ((True.hom_move (UltraPower.map late f) J (Terms.lim f (z i j))).trans (by rw [← Terms.mk_seq]; exact Blur.Steady.move_mk ..)))
      (L.action.hom_far (QuaternionForms.move J <| Terms.seq f (z i j) ·) ξ)
  refine (mat_apply (fun i j => (L.ambient h).act (QuaternionForms.move J (Terms.lim f (z i j)))) (fun j => L.action.far (T.cls (v · j))) i).trans ((Finset.sum_congr rfl fun j _ => e j (T.cls (v · j))).trans ?_)
  simp only [T.map_cls, ← map_sum]; exact congrArg (L.action.far <| T.cls ·) (funext fun q => by simp)

omit [Fintype Ω] in
theorem Action.same_limitSubmodule_of_length_eq_zero (α : Action 𝔽 A T) {U V : ∀ q, Submodule (R q) (Ω → A q)} (a : T.len U V = 0) (b : T.len V U = 0) : Same T.G (α.subs U) (α.subs V) :=
  (Same.map (G := T.G) (A := T.lim U) (B := T.lim V) ⟨(T.len_lim ..).trans a, (T.len_lim ..).trans b⟩ T.cols).map _

theorem Limit.len_of_le (T : Limit R) {U V : ∀ q, Submodule (R q) (A q)} (l : ∀ q, U q ≤ V q) : T.len U V = 0 := (congrArg _ (funext fun q => (T.ℓ q).eq_zero (l q))).trans ultralimit_const₂
end

variable [OpField k] [Consts K X.self.Fn] (S : I → Pairing X) [∀ i, Consts k (S i).Φ] (R N : I × ℕ → Type) [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)]
  [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)]

def onValues (q : I × ℕ) : 𝔽 →+* Module.End (R q) (N q) :=
  (Module.toModuleEnd _ (S := (S q.1).Φ) _).comp ((moveHom (even.trans even)).comp ((S q.1).ι.toRingHom.comp (ev.comp ev)))

variable {S R N} {c : LevelIndexing I} {T : Limit R} {Γ} (L : Z.Lattices Q c.fst T.𝒰 T.ℓ (onValues S R N) Γ) (𝓔 : Set (P → ℝ)) (V : Set Site) {J : Site ↪ Site}

variable (k) in
def Stands (t : ℚ) (U : ∀ q, Submodule (R q) (Ω → N q)) (A : Submodule (∀ q, R q) (Ω → L.action.Far)) : Prop :=
  IsBased k S T 𝓔 (placed V) U ∧ (∀ q, U q ≤ pi .univ fun _ => c.fst.row Q Γ t q) ∧ Same T.G A (L.action.subs U)

variable {L 𝓔 V} {a t : ℚ} {A B : Submodule (∀ q, R q) (Ω → L.action.Far)}

omit [Fintype Ω'] in
theorem mat_comm (on : Set.range J ⊆ even '' V) (z : Ω' → Ω → 𝔽) (q) (φ : (S q.1).Φ) (off : Lies (placed V)ᶜ φ) (ξ : Ω → N q) :
    letI g := mat fun i j => onValues S R N q (move J (z i j)); g (φ • ξ) = φ • g ξ := funext fun i => by
  simp only [mat_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => (mul_smul ..).symm.trans (.trans (congrArg (· • ξ j) ?_) (mul_smul ..))
  exact ((lies_move (even.trans even) ((S q.1).ι.lies_iff.2 (lies_move even (lies_move even (lies_move J (OpField.lies (z i j))))))).apart off 
    (Set.disjoint_compl_right_iff_subset.2 (Set.image_mono (Set.image_mono (Set.image_mono (by simpa)))))).commute.eq

theorem IsBased.stands {U} (k' : IsBased k S T 𝓔 (placed V) U) (l : ∀ q, U q ≤ c.fst.row Q Γ t q) :
    Stands k L 𝓔 V t (fun q => .pi .univ fun _ => U q) (.pi .univ fun _ : Ω => L.action.sub U) :=
  have s := L.action.same_sub U
  ⟨k'.pi Ω, fun q => pi_mono fun _ _ => l q, by rw [Action.subs, T.cols_pi, map_pi]; exact ⟨by simp [s.2], by simp [s.1]⟩⟩

namespace Stands
variable {U W : ∀ q, Submodule (R q) (Ω → N q)}

theorem congr (s : Same T.G B A) : Stands k L 𝓔 V t U A → Stands k L 𝓔 V t U B := .imp_right (.imp_right s.trans)

theorem sup : Stands k L 𝓔 V t U A → Stands k L 𝓔 V t W B → Stands k L 𝓔 V t (fun q => U q ⊔ W q) (A ⊔ B) := fun ⟨a, b, c⟩ ⟨x, y, z⟩ =>
  ⟨a.sup x, fun q => sup_le (b q) (y q), (c.sup z).trans (.of_eq (by simp only [Action.subs, T.lim_sup, Submodule.map_sup]))⟩

variable {g : ∀ q, (Ω → N q) →ₗ[R q] Ω' → N q} {M : (Ω → L.action.Far) →ₗ[∀ q, R q] Ω' → L.action.Far} (comm : ∀ q (φ : (S q.1).Φ), Lies (placed V)ᶜ φ → ∀ ξ, g q (φ • ξ) = φ • g q ξ)
  (near : T.len (fun q => (pi .univ fun _ => c.fst.row Q Γ t q).map (g q)) (fun q => pi .univ fun _ => c.fst.row Q Γ a q) = 0)
  (eq : ∀ U, (L.action.subs U).map M = L.action.subs fun q => (U q).map (g q))
include comm near eq

theorem map (rows : IsBased k S T 𝓔 (placed V) (c.fst.row Q Γ a)) :
    Stands k L 𝓔 V t U A → Stands k L 𝓔 V a (fun q => (U q).map (g q) ⊓ pi .univ fun _ => c.fst.row Q Γ a q) (A.map M) := fun ⟨based, le, same⟩ => by
  refine ⟨(based.map comm).inf_comap (g := fun _ => .id) (fun _ _ _ _ => rfl) (rows.pi Ω'), fun _ => inf_le_right,
    (same.map _).trans ((Same.of_eq (eq U)).trans (L.action.same_limitSubmodule_of_length_eq_zero ?_ (by exact T.len_of_le fun _ => inf_le_left)))⟩
  exact bot_unique ((ultralimit_mono₂ fun q => ((T.ℓ q).self_inf ..).trans_le ((T.ℓ q).mono_left (map_mono (le q)))).trans near.le)

theorem inf_comap {U' B} : Stands k L 𝓔 V t U A → Stands k L 𝓔 V a U' B → Stands k L 𝓔 V t (fun q => U q ⊓ (U' q).comap (g q)) (A ⊓ B.comap M) := by
  rintro ⟨based, le, same⟩ ⟨based', le', same'⟩
  have key := based.inf_comap comm based'
  replace near := bot_unique ((ultralimit_mono₂ fun q => (T.ℓ q).mono_left (map_mono (le q))).trans near.le)
  have mono {Ω : Type} {U U' : ∀ q, Submodule (R q) (Ω → N q)} (l : ∀ q, U q ≤ U' q) : L.action.subs U ≤ L.action.subs U' := map_mono (map_mono (T.lim_mono l))
  have sub : L.action.subs (fun q => U q ⊓ (U' q).comap (g q)) ≤ L.action.subs U ⊓ (L.action.subs U').comap M :=
    le_inf (mono fun _ => inf_le_left) (map_le_iff_le_comap.1 ((eq _).trans_le (mono fun _ => map_le_iff_le_comap.2 inf_le_right)))
  refine ⟨key, fun q => inf_le_left.trans (le q), (same.inf ⟨bot_unique ((T.G.comap_le M ..).trans same'.1.le), bot_unique ((T.G.comap_le M ..).trans same'.2.le)⟩).trans ⟨?_, T.G.eq_zero sub⟩⟩
  have := T.G.add_of_le inf_le_left sub
  rw [T.G.self_inf, ← T.G.map_left, eq, (L.isEven _).limitSubmodule_eq_length near (T.len_of_le le'), (L.isEven t).limitSubmodule_eq_length (T.len_of_le le) (T.len_of_le fun q => inf_le_left.trans (le q))] at this
  simp only [Limit.len, Gauge.self_inf, Gauge.map_left] at this
  refine (ENNReal.add_right_inj (ne_top_of_le_ne_top ?_ (ultralimit_mono₂ fun q => (T.ℓ q).mono (le q) (pi_univ_bot.trans_le bot_le)))).1 (this.trans (add_zero _).symm)
  simp only [Gauge.pi, ultralimit_sum]; exact ENNReal.sum_ne_top.2 fun _ _ => L.finite t
end Stands

set_option maxHeartbeats 800000 in
theorem exists_realises [∀ i, Serves k (S i).Φ] (F : ∀ i, Lifted K k (S i)) (slopes : HasSlopes k S 𝓔 (F · |>.reach)) (const : ∀ a, f (emb K Y.F a) = emb K 𝔽 a)
    (row : IsBased k S T 𝓔 ∅ (c.fst.row Q Γ t)) (each : ∀ i, ulim late (fun n => T.ℓ (i, n) (c.fst.row Q Γ t _) ⊥) ≠ ∞) {W} (based : IsBased k S T 𝓔 ∅ W)
    (le : ∀ q, W q ≤ c.fst.row Q Γ t q) (full : ∀ a ∈ QuaternionForms.consts Y.Lim, ∀ ξ ∈ L.action.sub W, (L.ambient h).act a ξ ∈ L.action.sub W)
    (M : Presentation Y.Lim (∀ q, R q) n) (j : M.W ≃ₗ[∀ q, R q] (L.ambient h).Γ t)
    (act : ∀ a ξ, (j (M.const a ξ)).1 = (L.ambient h).act a (j ξ)) {U : Fin n → _}
    (true : ∀ r, Stands k L 𝓔 V t (U r) ((coeffs M r).map ((Submodule.subtype _ ∘ₗ j.toLinearMap).compLeft _)))
    {null} (ker : null = (L.action.sub W).comap (Submodule.subtype _ ∘ₗ j.toLinearMap)) :
    ∃ C : Realises (S := (F · |>.whole)) c (F · |>.gens) (fractions S 𝓔) (fun q => (F q.1).times (R q) (N q)) T M null,
      C.W = c.fst.row Q Γ t ∧ C.nil = W ∧ C.V = V ∧ C.U = (·.elim (fun q => pi .univ fun _ => c.fst.row Q Γ t q) U) ∧ ∀ ξ, L.action.far (C.ι ξ) = j ξ := by
  subst ker
  obtain ⟨ι, range, far⟩ : ∃ ι : M.W →ₗ[∀ q, R q] T.Space N, ι.range = T.G.closure (T.lim (c.fst.row Q Γ t)) ∧ L.action.far ∘ₗ ι = Submodule.subtype _ ∘ₗ j.toLinearMap :=
    let ⟨ι, a, b⟩ := (L.isEven t).exists_lift; ⟨ι ∘ₗ j.toLinearMap, (j.range_comp ι).trans a, LinearMap.ext fun _ => b _⟩
  have val (ξ) : L.action.far (ι ξ) = j ξ := DFunLike.congr_fun far ξ
  have top : Same T.G (map ι ⊤) (T.lim (c.fst.row Q Γ t)) := Submodule.map_top ι ▸ range ▸ (Same.closure _).symm
  choose bU lU same using true
  have steady {N A : I × ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)]
      [∀ q, Module (S q.1).Φ (N q)] [∀ q, SMulCommClass (S q.1).Φ (R q) (N q)] {V}
      {U : ∀ q, Submodule (R q) (N q)} (b : IsBased k S T 𝓔 (placed V) U) (m : ℕ) (l : ∀ q, T.ℓ q (U q) ⊥ ≤ m * T.ℓ q (c.fst.row Q Γ t q) ⊥) :=
    b.isSteady (M := A) F slopes (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (L.finite t)) ((ultralimit_mono₂ l).trans (ultralimit_const_mul (by simp)).le)) fun i =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (each i)) ((ultralimit_mono₂ fun n => l (i, n)).trans (ultralimit_const_mul (by simp)).le)
  have exact (q) : ((F q.1).times (R q) (N q)).IsExact := fun ψ => ⟨⟨⟨fun a : _ →+ N q => a ψ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let U' (r : Option (Fin n)) := r.elim (fun q => pi .univ fun _ => c.fst.row Q Γ t q) U
  have b : ∀ r, IsBased k S T 𝓔 (placed V) (U' r) | none => (row.mono bot_le).pi _ | some r => bU r
  have l (q) : ∀ r, U' r q ≤ pi .univ fun _ => c.fst.row Q Γ t q | none => le_rfl | some r => lU r q
  refine ⟨⟨ι, fun _ _ e => j.injective (Subtype.ext (by rw [← val, e, val])), fun a => ?_, V, _, W, U', ⟨steady (row.mono bot_le) 1 (by simp) _ exact fun _ _ _ => rfl,
    steady (based.mono bot_le) 1 (fun q => by simpa using (T.ℓ q).mono_left (le q)) _ exact fun _ _ _ => rfl,
    fun r => ?_⟩, fun q => ⟨le q, l q⟩, fun q _ v w => ?_, fun a ξ m => ?_, top, ?_, ?_⟩, rfl, rfl, rfl, rfl, val⟩
  · obtain ⟨z, good, eq⟩ := h.exists_good (a := 0) (s := a) (by simpa [sections] using Blur.const_mem a.2)
    obtain ⟨ζ, rep⟩ := UltraPower.mk_surjective late (value Y a)
    have zero : UltraPower.mk late (Terms.seq f z - (emb K 𝔽 <| ζ ·)) = 0 := by
      rw [map_sub, Terms.mk_seq, eq, Models.coe_eq, ← rep, UltraPower.map_mk, UltraPower.map_mk]; simp [const]
    refine ⟨ζ, fun i => move (even.trans even) ((S i).ι (ev (ev (Terms.seq f z (c.term i))))), rep, ?_, fun ξ => sub_eq_zero.1 ((L.isEven t).eq_zero
      (sub_mem (range.le ⟨_, rfl⟩) (T.map_mem (zero_add t ▸ good.2 L t :) (range.le ⟨ξ, rfl⟩))) ?_)⟩
    · have := UltraPower.tendsto_rank late (Terms.seq f z - (emb K 𝔽 <| ζ ·))
      rw [zero, norm_zero] at this
      refine (this.comp (f := c.term) (x := T.𝒰.map Prod.fst) L.runs.term).congr fun i => ?_
      refine (Grand.Variety.norm_hom ((moveHom (even.trans even)).comp ((S i).ι.toRingHom.comp (ev.comp ev))) _).symm.trans (congrArg _ ((map_sub ..).trans ?_))
      exact congrArg (fun s => _ - move (even.trans even) ((S i).ι s)) (by simp : ev (ev (emb K 𝔽 (ζ (c.term i)))) = emb K 𝔽 (ev (ev (ζ (c.term i)))))
    rw [map_sub, val, act, ← val, ← eq, L.ambient_act, L.action.hom_far]; exact sub_self _
  · exact steady (b r) n (fun q => ((T.ℓ q).mono (l q r) (pi_univ_bot.trans_le bot_le)).trans (by simp [-pi_univ_bot])) _
      (fun q ψ => let ⟨v, e⟩ := exact q ψ; ⟨v.compLeft _, fun _ _ => funext fun _ => e ..⟩) fun _ _ _ => rfl
  · refine ((F q.1).plain.positive (T.ℓ q) (.range v) _ fun a m => ?_).trans ((T.ℓ q).mono (iSup_range ..).le (le_iSup₂_of_le w (mem_span_singleton_self w) (Submodule.map_top _).ge))
    obtain ⟨a, rfl⟩ := (F q.1).plain.consts.le m; exact row.full q ((OpField.lies a).mono (by simp))
  · exact mem_comap.2 (Set.mem_of_eq_of_mem (act a ξ) (full a a.2 _ m))
  · refine .trans (.of_eq ?_) (Same.closure _).symm
    have sub : T.G.closure (T.lim W) ≤ T.G.closure (T.lim (c.fst.row Q Γ t)) := by simpa [T.G.le_closure_iff] using T.len_of_le le
    rw [← far, comap_comp, map_comap_eq, range]
    exact le_antisymm (fun ξ ⟨m, x, i, e⟩ => sub_eq_zero.1 ((L.isEven t).eq_zero (sub_mem (sub i) m) (by rw [map_sub, e, sub_self])) ▸ i) (le_inf sub (le_comap_map ..))
  have near (A : Submodule _ (Fin n → M.W)) : T.G (A.map (ι.compLeft _)) (pi .univ fun _ => T.lim (c.fst.row Q Γ t)) = 0 :=
    bot_unique ((T.G.mono_left (map_mono (le_top.trans (pi_top .univ).ge))).trans (by rw [map_pi, T.G.pi]; simp only [top.1]; simp))
  rintro (_ | r)
  · refine .trans ⟨near _, ?_⟩ (.of_eq (T.cols_pi _).symm)
    rw [Option.elim, ← pi_top .univ, map_pi, T.G.pi]; simp only [top.2]; simp
  have a := (T.len_cols ..).trans (T.len_of_le (lU r))
  replace same := same r
  rw [T.cols_pi] at a; rw [← far, show (L.action.far ∘ₗ ι).compLeft (Fin n) = L.action.far.compLeft _ ∘ₗ ι.compLeft _ from rfl, map_comp] at same
  exact ⟨((L.isEven t).map_cols (near _) a).symm.trans same.1, ((L.isEven t).map_cols a (near _)).symm.trans same.2⟩

end FormsAsCovers.Summit.Robustness.Bridge
