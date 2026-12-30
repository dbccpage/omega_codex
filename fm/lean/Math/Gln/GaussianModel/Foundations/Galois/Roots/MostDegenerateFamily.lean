import Gln.GaussianModel.Foundations.Galois.Roots.FreeSubquotients
import Gln.GaussianModel.Foundations.Galois.Roots.Limit

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set

theorem exists_last {J : Type*} {K : Set (J → ℝ)} (c : IsCompact K) (n : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, ∀ s > 0, ∀ t > 0, (∀ j, (s + t) * x j ≤ s * y j + t * z j) → y = x := by
  let 𝓕 := {F : Set (J → ℝ) | F ⊆ K ∧ F.Nonempty ∧ IsClosed F ∧
    ∀ x ∈ F, ∀ y ∈ K, ∀ z ∈ K, ∀ s > 0, ∀ t > 0, (∀ j, (s + t) * x j ≤ s * y j + t * z j) → y ∈ F}
  obtain ⟨F, -, ⟨l, ⟨x, m⟩, cl, face⟩, min⟩ := zorn_superset_nonempty 𝓕 (fun C h ch ⟨F, m⟩ =>
    have : Nonempty C := ⟨F, m⟩
    ⟨⋂₀ C, ⟨(sInter_subset_of_mem m).trans (h m).1, IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (IsChain.directedOn (r := fun a b : Set (J → ℝ) => b ≤ a) ch.symm)
      (fun _ m => (h m).2.1) (fun _ m => c.of_isClosed_subset (h m).2.2.1 (h m).1) fun _ m => (h m).2.2.1, isClosed_sInter fun _ m => (h m).2.2.1,
      fun x a y b z c s d t e f F m => (h m).2.2.2 x (a F m) y b z c s d t e f⟩, fun _ => sInter_subset_of_mem⟩)
    K ⟨le_rfl, n, c.isClosed, by tauto⟩
  have const j : ∃ r, ∀ y ∈ F, y j = r := by
    obtain ⟨w, k, max⟩ := (c.of_isClosed_subset cl l).exists_isMaxOn ⟨x, m⟩ (continuous_apply j).continuousOn
    refine ⟨w j, fun y m => (min (y := F ∩ {y | y j = w j}) ⟨inter_subset_left.trans l, ⟨w, k, rfl⟩,
      cl.inter (isClosed_eq (continuous_apply j) continuous_const), fun x a y b z c s d t e f => ?_⟩ inter_subset_left m).2⟩
    have hy := face x a.1 y b z c s d t e f
    have hz : z j ≤ w j := max (face x a.1 z c y b t e s d fun j => by linarith [f j])
    exact ⟨hy, le_antisymm (max hy) (le_of_mul_le_mul_left (by nlinarith [(show x j = w j from a.2) ▸ f j]) d)⟩
  exact ⟨x, l m, fun y b z c s d t e f => funext fun j => let ⟨_, h⟩ := const j; (h y (face x m y b z c s d t e f)).trans (h x m).symm⟩

variable {L N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def expressions (φ : Lax L N) : Class N :=
  let p {ι : Type} [Finite ι] (C : N.Sub ι) := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α) (g : Mat β α) (f : Mat β ι),
    ((φ A).comap g).map f = C
  have key {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {C D} : p C → p D → p (C ⊓ comap m D) := by
    rintro ⟨α, β, _, _, A, g, f, rfl⟩ ⟨α', β', _, _, A', g', f', rfl⟩
    refine ⟨_, _, inferInstance, inferInstance, (A.prod A').prod ⊥, (g.prod g').pair (f'.comp .snd - m.comp (f.comp .fst)), f.comp .fst, ?_⟩
    ext x
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, (Equiv.sumArrowEquivProdArrow β β' N.M).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, ← Pi.sub_def, sub_eq_zero]; grind
  have top {ι : Type} [Finite ι] : p (⊤ : N.Sub ι) := ⟨ι, ι, ‹_›, ‹_›, ⊤, 1, 1, by simp⟩
  ⟨p, top, fun h k => by simpa using key 1 h k,
    fun {_ _ _ _ m _} ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, A, g, m.comp f, by rw [← e, Lin.Sub.map_map]⟩, fun h => by simpa using key _ top h⟩

variable [Sited L] [Sited N]

def ranks (φ : Lax L N) (p : Σ m n, L.Sub (Fin n) × Mat (Fin m) (Fin n)) : ℝ := rk ((φ p.2.2.1).comap p.2.2.2)

theorem rk_eq_of_ranks {N' : Lin} [Sited N'] {φ : Lax L N} {ψ : Lax L N'} (h : ranks ψ = ranks φ) (A : L.Sub ι) (g : Mat κ ι) :
    rk ((ψ A).comap g) = rk ((φ A).comap g) := by
  let e := Finite.equivFin ι; let e' := Finite.equivFin κ
  have key {N : Lin} [Sited N] (φ : Lax L N) : ranks φ ⟨_, _, A.reindex e, (Mat.pull e.symm).comp (g.comp (.pull e'))⟩ = rk ((φ A).comap g) := by
    rw [← rk_reindex e', ranks]; congr 1; ext; simp
  rw [← key, h, key]

variable (L) in
theorem isCompact_ranks : IsCompact {x | ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x} := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 m => ?_
  choose N _ φ h e using fun x => show ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧
      ((∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x) → ranks φ = x) from
    (em _).elim (fun ⟨N, _, φ, h, e⟩ => ⟨N, _, φ, h, fun _ => e⟩) fun n : ¬∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x =>
      ⟨L, _, _, .id, n.elim⟩
  let P := Families.supported N
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  have p {ι : Type} [Finite ι] (X : L.Sub ι) : P fun i => φ i X := (exists_on X).imp fun _ o => ⟨o.1, fun i => (h i).on o.2⟩
  refine ⟨_, ⟨K, ‹_›, ⟨fun X => Λ.lim fun i => φ i X, by simp, by simp,
    fun {_ _ _ _ f X Y} l => (Λ.lim_mono (p X) (P.comap (p Y)) (.of_forall fun i => (φ i).le_comap l)).trans (Λ.lim_comap f (p Y)).le⟩,
    ⟨by simp [(h _).map_perm, p], ?_, fun a => tendsto_nhds_unique (Λ.tendsto_rk (p _)) (by simp [(h _).rk_eq a]),
      fun a b s i => by simp [(h _).map_sup a b s i, p]⟩, rfl⟩, tendsto_id'.1 (tendsto_pi_nhds.2 fun j => ?_)⟩
  · rintro ι _ A a κ _ Y ⟨S, x, y⟩
    obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    obtain ⟨g, k, T, e, e', o⟩ := Λ.exists_apart (p A) q x y
    replace p := P.perm_mem g (p A); replace q := P.perm_mem k q
    dsimp only; rw [← e, ← e', ← Λ.lim_tens p q]
    exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => ((h i).free a).perm g ⟨T, o i⟩) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))
  · rw [ranks, ← Λ.lim_comap _ (p _)]
    exact (Λ.tendsto_rk (P.comap (p _))).congr' (mem_of_superset m fun x k => congrFun (e x k) j)

variable (L) in
theorem exists_degenerate : ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ∀ {ι : Type} [Finite ι] {C : N.Sub ι}, expressions φ C → Free C := by
  obtain ⟨_, ⟨N, _, φ, h, rfl⟩, last⟩ := exists_last (isCompact_ranks L) ⟨_, L, _, _, .id, rfl⟩
  refine ⟨N, _, φ, h, ?_⟩
  rintro ι _ _ ⟨α, β, _, _, A, g, f, rfl⟩ κ _ X d
  obtain rfl | hb := eq_or_ne X ⊥; · simp
  obtain rfl | ht := eq_or_ne X ⊤; · simp [mul_comm]
  obtain ⟨S, R, -, c, d, o, x⟩ := d.exists_countable
  obtain ⟨N₁, N₂, _, _, ψ₁, ψ₂, s, t, h₁, h₂, s0, t0, mean⟩ := exists_two_spaces c x hb ht
  have le j : (s + t) * ranks φ j ≤ s * ranks (ψ₁.comp φ) j + t * ranks (ψ₂.comp φ) j := by
    simp only [ranks, ← (mean _).1]; gcongr <;> exact Lax.comap_le ..
  have m₁ := h₁.comp h; have m₂ := h₂.comp h
  have e₁ := last _ ⟨_, _, _, m₁, rfl⟩ _ ⟨_, _, _, m₂, rfl⟩ s s0 t t0 le
  have e₂ := last _ ⟨_, _, _, m₂, rfl⟩ _ ⟨_, _, _, m₁, rfl⟩ t t0 s s0 fun j => by linarith [le j]
  have up {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) : rk (ψ ((φ A).comap g)) ≤ rk ((φ A).comap g) :=
    (rk_mono (ψ.comap_le ..)).trans (rk_eq_of_ranks e A g).le
  have down {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) (l : rk ((φ A).comap g) ≤ rk (ψ ((φ A).comap g))) :
      rk (((φ A).comap g).map f) ≤ rk (ψ (((φ A).comap g).map f)) := by
    have a := rk_eq_of_ranks e A g
    have b := rk_eq_of_ranks e (A.prod ⊥) (g.pair f)
    simp only [Lax.comp_apply, Lax.map_prod, Lax.map_bot, comap_pair_prod] at a b
    refine le_trans ?_ (rk_mono (ψ.map_le ..))
    rw [eq_of_le_of_rk_le (ψ.comap_le (φ A) g) (a.trans_le l)]
    linarith [rk_exact f ((φ A).comap g), rk_exact f ((ψ (φ A)).comap g)]
  have u₁ := up e₁; have u₂ := up e₂; have m := (mean ((φ A).comap g)).1
  have d₁ := down e₁ (le_of_mul_le_mul_left (by linear_combination t * u₂ - m) s0)
  have d₂ := down e₂ (le_of_mul_le_mul_left (by linear_combination s * u₁ - m) t0)
  rw [(mean _).2 (On.compl o d.symm)]; congr 1
  exact d₁.antisymm' (le_of_mul_le_mul_left (by linear_combination t * d₂ + (mean (((φ A).comap g).map f)).1) s0)

variable (L) in
theorem exists_good_field : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : Lax L Ω), Good φ := by
  obtain ⟨N, _, φ, h, free⟩ := exists_degenerate L
  let P := expressions φ
  have m {ι : Type} [Finite ι] (A : L.Sub ι) : P (φ A) := ⟨ι, ι, ‹_›, ‹_›, A, 1, 1, by simp⟩
  have st {ι : Type} [Finite ι] (k) {C : N.Sub ι} : P C → P (perm k C) :=
    fun ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, perm k A, g, f, by simp [← e, h.map_perm]⟩
  let _ : Tensor P.lin := { toSited := P.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← P.rk_incl]; simpa [tens] using free (P.incl_mem X) ⟨S, (P.on_incl @st).2 x, (P.on_incl @st).2 y⟩ }
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := exists_complete P.lin
  let ψ : Lax L P.lin := ⟨fun A => P.toLin _ (m A), P.incl_eq_iff.1 (by simp), P.incl_eq_iff.1 (by simp), φ.le_comap⟩
  exact ⟨Ω, _, ‹_›, j.toLax.comp ψ, .comp ⟨j.map_perm, fun _ _ _ _ => rk_tens, by simp, by simp⟩
    ⟨fun g X => P.incl_eq_iff.1 (h.map_perm g X), fun _ _ _ _ => rk_tens, h.rk_eq, fun a b s i => P.incl_eq_iff.1 (h.map_sup a b s i)⟩⟩

end GaussianFoundations.Galois
