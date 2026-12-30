import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.DeFinetti
import Gln.GaussianModel.AllRanks.LefschetzLift.UltraLimit

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set RamanujanBound Filter Topology Grand
open Grand.Lift (Seen Fixed Like home)
open GaussianFoundations.TestsBoundedBy (odd)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K : Type} [OpField K] {𝕍 : Ambient 𝔽 K} {β : 𝔽.nef} {ν : PolyFun G →ₗ[ℝ] ℝ} {ℛ : Set (Arrow 𝕍 × ℝ)}

theorem Source.eventually_seen {σ : A →+* K} {S} (N : Source 𝔽 σ S) (g) : ∀ᶠ k in atTop, Seen (N.sec g) (.range k) :=
  (N.seen g).elim fun F h => (tendsto_finset_range.eventually_ge_atTop F).mono fun _ l ξ m z => h ξ m fun i n => z i (l n)

structure Source.ExactFor {G' B' 𝕊' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike 𝕊' B'] [AddSubgroupClass 𝕊' B'] {𝒜' : G' → 𝕊'} [GradedRing 𝒜']
    {r'} {σ : A →+* K} {S} (N : Source 𝔽 σ S) (𝔹 : Axes 𝒜' r') (v : B' →+* A) (h : 𝔽.nef) : Prop where
  mem (i) : ∃ a ∈ 𝒜 h, 𝔽.val a = v (𝔹.x i)
  central (i b) : Commute (v (𝔹.x i)) b
  lies (i) : Lies S (σ (v (𝔹.x i)))
  exact (g) : Acyclic 𝔹 (σ.comp v) fun k => (N.sec (g + k • h) : Set (ℕ → K))

theorem smul_mem_of_span {s : Set (ℕ → K)} {g : 𝔖} {Y : Submodule Kᵐᵒᵖ (ℕ → K)} (h : ∀ ξ ∈ s, g • ξ ∈ Y) {ξ} (m : ξ ∈ Submodule.span Kᵐᵒᵖ s) : g • ξ ∈ Y := by
  induction m using Submodule.span_induction with
  | mem x m => exact h x m
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul c _ _ a => convert Submodule.smul_mem _ (.op (g • c.unop)) a using 1; ext; simp

theorem fg_ker {N : Submodule Kᵐᵒᵖ (ℕ → K)} (fg : N.FG) (x : K) : (N ⊓ (each x).ker).FG := 
  have sat : Saturated (⊥ : Submodule Kᵐᵒᵖ (ℕ → K)) := LinearMap.iInf_ker_proj (R := Kᵐᵒᵖ) (φ := fun _ : ℕ => K) ▸ .iInf fun _ => .comap saturated_bot _
  Saturated.fg_inf (sat.comap (each x)) fg

open scoped Grand.Lift in
theorem Ranks.lifted [Algebra ℚ K] (h : Ranks 𝕍 β ν ℛ) (pos : 0 < ν point) : Nonempty (Lifted 𝕍 β ν ℛ ⊤) := by
  have X n := (h.lifted_le pos (n + 1)).some
  obtain ⟨L, _, ⟨φ⟩⟩ := Grand.Lift.exists_ultra fun n => (X n).K'
  let T := φ.toRingHom.comp (RingHom.pi fun n => (X n).T)
  have late k : ∀ᶠ n in atTop, k ≤ n + 1 := (tendsto_add_atTop_nat 1).eventually_ge_atTop k
  have spec {N k} s := φ.lim_spec (X · |>.j) (fun n => (X n).fg N) (fun n => (X n).fixed N) ((late k).mono fun n l => (X n).seen l s)
    (tendsto_const_nhds.congr' ((late k).mono fun n l => ((X n).rank l s).symm))
  have map (M : ∀ n, Submodule (X n).K'ᵐᵒᵖ (ℕ → (X n).K')) x : (φ.lim M).map (each (T x)) = φ.lim fun n => (M n).map (each ((X n).T x)) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (φ.lim_le.2 fun ξ m => Submodule.mem_comap.2 ?_)) (φ.lim_le.2 fun ξ m => ?_)
    · convert φ.mem_lim (m.mono fun n => Submodule.mem_map_of_mem (f := each ((X n).T x))) using 1
      exact funext fun _ => (map_mul φ.toNHom ..).symm
    · obtain ⟨η, e⟩ := skolem.1 m
      exact ⟨_, φ.mem_lim (e.mono fun _ => And.left), funext fun i => (map_mul φ.toNHom ..).symm.trans (φ.congr (e.mono fun _ e => congrFun e.2 i))⟩
  have mono {M N : ∀ n, Submodule (X n).K'ᵐᵒᵖ (ℕ → (X n).K')} (l : ∀ᶠ n in atTop, M n ≤ N n) : φ.lim M ≤ φ.lim N :=
    φ.lim_le.2 fun _ m => φ.mem_lim ((l.and m).mono fun _ h => h.1 h.2)
  refine ⟨L, ⟨φ.toRingHom.comp (RingHom.pi fun n => (X n).j.toRingHom),
      fun g x => (congrArg φ.toNHom (funext fun n => map_smul (X n).j g x)).trans (map_smul φ.toNHom g _), RamanujanBound.norm_ringHom _⟩, T,
    ⟨fun a o => congrArg φ.toNHom (funext fun n => (X n).like.const a o),
      fun a b p q => (map_smul φ.toNHom ..).symm.trans (congrArg φ.toNHom (funext fun n => (X n).like.smul a b p q)), fun a _ o => ?_, fun u v => ?_⟩,
    fun N => φ.lim fun n => (X n).M N, fun N => (spec (N.eventually_seen β).exists.choose_spec).1.imp fun _ => And.left, fun N g f _ => smul_mem_of_span ?_,
    fun _ s => (spec s).2.1, fun _ s => (spec s).2.2,
    fun {N N' k x} _ s s' l ξ m => mono ((late k).mono fun n o => Submodule.map_le_iff_le_comap.2 ((X n).act_mem o s s' l)) ((map _ x).le ⟨ξ, m, rfl⟩),
    fun {a Z k} _ s s' e => (map ..).trans ((mono ((late k).mono fun n o => ((X n).onto o s s' e).le)).antisymm
      (mono ((late k).mono fun n o => ((X n).onto o s s' e).ge))), fun {a ρ k} _ s s' m => ?_⟩
  · choose T l c o using fun n => (X n).like.lies a o
    exact φ.toNHom.lies ⟨⋃ n, T n, iUnion_subset l, countable_iUnion c, fun g f => funext fun n => o n g fun _ m => f _ (mem_iUnion_of_mem n m)⟩
  · classical
    refine .trans ?_ (tendsto_nhds_unique (φ.tendsto_rk (X · |>.j) fun i k => Equiv.swap home (odd (u i)) • fun n => (X n).T (v k))
      (tendsto_const_nhds.congr fun n => ((X n).like.rk u v).symm))
    congr 2; ext i k; exact (map_smul φ.toNHom ..).symm
  · rintro _ ⟨ξ, m, rfl⟩
    convert φ.mem_lim (Eventually.mono m fun n => (X n).fixed N g f (ξ n)) using 1
    exact funext fun _ => (map_smul φ.toNHom ..).symm
  rw [map]
  refine (φ.lim_spec (X · |>.j) (fun n => ((X n).fg _).map _) (fun n g f => ?_)
    ((late k).mono fun n o => ((X n).seen o s').mono (Submodule.map_le_iff_le_comap.2 ((X n).act_mem (x := a.own) o s s' a.maps)))
    (tendsto_const_nhds.congr' ((late k).mono fun n o => ((X n).rank_map o s s' m).symm))).2.2
  rintro _ ⟨ξ, m, rfl⟩
  have := ((X n).like.lies a.own (S := ∅) (a.lies.mono (𝕍.subset.trans subset_union_left))).fixed (g := g) (by simpa using f)
  exact ⟨_, (X n).fixed _ g f ξ m, by ext; simp [this]⟩

namespace Lifted
variable (X : Lifted 𝕍 β ν ℛ ⊤) {N N' Z : Source 𝔽 𝕍.σ 𝕍.S} {a : Arrow 𝕍}

theorem rank_eq (N) : (Rk (X.M N) ⊥).toReal = ν N.chi / ν point := X.rank trivial (N.eventually_seen β).exists.choose_spec

theorem maps (x : 𝕍.own) (h : ∀ g, ∀ ξ ∈ N.sec g, x.1 • ξ ∈ N'.sec g) : ∀ ξ ∈ X.M N, X.T x • ξ ∈ X.M N' :=
  ((N.eventually_seen β).and (N'.eventually_seen β)).exists.elim fun _ s => X.act_mem trivial s.1 s.2 h

theorem mono (h : ∀ g, N.sec g ≤ N'.sec g) : X.M N ≤ X.M N' := fun ξ m => by simpa using X.maps 1 (N' := N') (fun g _ m => by simpa using h g m) ξ m

theorem map_eq (h : a.Short Z) : (X.M a.src).map (each (X.T a.own)) = X.M a.tgt :=
  ((a.src.eventually_seen β).and (a.tgt.eventually_seen β)).exists.elim fun _ s => X.onto trivial s.1 s.2 h

theorem rank_map_eq {ρ} (h : (a, ρ) ∈ ℛ) : (Rk ((X.M a.src).map (each (X.T a.own))) ⊥).toReal = ρ / ν point :=
  ((a.src.eventually_seen β).and (a.tgt.eventually_seen β)).exists.elim fun _ s => X.rank_map trivial s.1 s.2 h

theorem ker_eq (h : a.Short Z) : X.M Z = X.M a.src ⊓ (each (X.T a.own)).ker := by
  have add {K : Type} [OpField K] {N : Submodule Kᵐᵒᵖ (ℕ → K)} (fg : N.FG) x :
      (Rk (N ⊓ (each x).ker) ⊥).toReal = (Rk N ⊥).toReal - (Rk (N.map (each x)) ⊥).toReal := by
    rw [← Rk.map_add_ker (each x) N, ENNReal.toReal_add (Rk_ne_top (fg.map _) _) (Rk_ne_top (fg_ker fg x) _)]; simp
  have e : Z.chi = a.src.chi - a.tgt.chi := PolyFun.ext_ray 𝔸.h fun g => (𝔽.eventually_nef g).mono fun _ p => by
    simpa only [← (h _).1, ← (h _).2, Source.rank] using! add (a.src.fg ⟨_, p⟩) a.x
  refine Grand.Lift.eq_of_rank (X.fg _) (fg_ker (X.fg _) _) (le_inf (X.mono fun g => (h g).1.trans_le inf_le_left) fun ξ m =>
    X.seen (N := .zero ..) (k := 0) trivial (fun _ m _ => m) _ (X.maps a.own (fun g _ m => ((h g).1.le m).2) ξ m) (by simp)) ?_
  rw [add (X.fg _), X.map_eq h, X.rank_eq, X.rank_eq, X.rank_eq, e, map_sub, sub_div]

theorem acyclic {G' B' 𝕊' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike 𝕊' B'] [AddSubgroupClass 𝕊' B'] {𝒜' : G' → 𝕊'} [GradedRing 𝒜'] {r'}
    {𝔹 : Axes 𝒜' r'} {v : B' →+* A} {h : 𝔽.nef} {S} (l : S ⊆ 𝕍.S) (N : Source 𝔽 𝕍.σ S) (ex : N.ExactFor 𝔹 v h) {m : K →+* K} (o : ∀ a, Lies Sᶜ (m a))
    (c : ∀ a b, Commute (m a) (𝕍.σ b)) (Q : Folds 𝔹 (𝕍.toOwnSubring.comp v)) (q : ∀ U V, (Q.E U V).1 ∈ m.range ∧ Lies 𝕍.S (Q.E U V).1) (g) :
    Acyclic 𝔹 ((X.T.comp 𝕍.toOwnSubring).comp v) fun k => (X.M ((N.twist (g + k • h)).mono l) : Set (ℕ → X.K')) := by
  obtain ⟨P, pd, pe, p⟩ : ∃ P : Folds 𝔹 (𝕍.σ.comp v), P.d = Q.d ∧ (∀ k, P.e k = Q.e k) ∧ ∀ U V, P.E U V ∈ m.range ∧ Lies 𝕍.S (P.E U V) :=
    ⟨Q.map 𝕍.own.subtype, Q.map_d _, Q.map_e _, q⟩
  have st {x} (h : x ∈ m.range) g : ∀ ξ ∈ N.sec g, x • ξ ∈ N.sec g := h.elim fun a e => e ▸ N.smul_mem g (o a)
  have range k : P.e k ∈ m.range := sum_mem fun _ _ => (p ..).1
  have this k : ∃ C : Source 𝔽 𝕍.σ 𝕍.S, ∀ a, C.sec a = (N.sec (a + g + (k - 1) • h)).map (each (P.e k)) := by
    obtain ⟨u, e⟩ := range k
    exact ⟨(N.twist (g + (k - 1) • h)).scale (u := u) o (e ▸ lies_sum fun _ _ => (p ..).2) l (e ▸ P.e_mul_e k) (c u), 
      fun a => congr((N.sec $((add_assoc a g _).symm)).map (each $e))⟩
  choose C hC using this
  have lies : Lies 𝕍.S P.d := lies_sum fun _ _ => lies_sum fun i _ => (lies_mul ((ex.lies i).mono l) (p ..).2).of fun g e => by rw [smul_comm]; exact congrArg _ e
  have comm b : Commute P.d (𝕍.σ b) := .sum_left _ _ _ fun _ _ => .sum_left _ _ _ fun i _ =>
    (((ex.central i b).map 𝕍.σ).mul_left ((p ..).1.elim fun a e => e ▸ c a b)).smul_left _
  have eq k a : ((C k).sec a).map (each P.d) = (C (k + 1)).sec a ⊓ (each P.d).ker := by
    rw [hC, hC]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, n, rfl⟩, rfl⟩
      obtain _ | k := k; simp
      exact ⟨⟨_, P.d_mem (fun _ _ => st (p ..).1 _) (Y := N.sec (a + g + (k + 1) • h))
        (fun i _ n => (ex.mem i).elim fun _ e => by rw [RingHom.comp_apply, ← e.2]; exact N.act_mem (by simpa [add_smul] using e.1) n) n, (P.d_e ..).symm⟩, P.d_d _⟩
    · rintro _ ⟨⟨v, n, rfl⟩, z⟩
      obtain ⟨w, n, e⟩ := (P.acyclic_iff (V := fun k => N.sec (a + g + k • h)) fun _ _ _ => st (p ..).1 _).1 (ex.exact _) k v n z
      exact ⟨_, ⟨w, n, rfl⟩, e⟩
  have this k : ∃ Z : Source 𝔽 𝕍.σ 𝕍.S, ∀ a, Z.sec a = (C k).sec a ⊓ (each P.d).ker := by
    induction k with
    | zero => exact ⟨.zero .., fun a => (bot_unique fun ξ h => by obtain ⟨v, -, rfl⟩ := (hC 0 a).le h.1; simp).symm⟩
    | succ k h => exact h.elim fun Z h => ⟨(C k).image Z (C (k + 1)) lies (fun _ => comm _) h fun a ξ n => ((eq k a).le ⟨ξ, n, rfl⟩).1, eq k⟩
  choose Z hZ using this
  let d k : Arrow 𝕍 := ⟨C k, Z (k + 1), P.d, lies, comm, fun a ξ n => ((eq k a).trans (hZ ..).symm).le ⟨ξ, n, rfl⟩⟩
  have short k : (d k).Short (Z k) := fun a => ⟨hZ k a, (hZ ..).trans (eq k a).symm⟩
  have own k : X.T (d k).own = (Q.map X.T).d := (congrArg X.T (Subtype.ext pd)).trans (Q.map_d _).symm
  refine ((Q.map X.T).acyclic_iff (V := fun k => X.M ((N.twist (g + k • h)).mono l)) fun U V k => X.maps _ fun _ => st (q U V).1 _).2 fun k v n z => ?_
  replace n : (Q.map X.T).e (k + 1) • v ∈ X.M (C (k + 1)) ⊓ (each (X.T (d (k + 1)).own)).ker :=
    ⟨Q.map_e X.T _ ▸ X.maps (N' := C (k + 1)) _ (fun a ξ n => (hC _ a).ge ⟨ξ, by rwa [add_assoc], congrArg (· • ξ) (pe _)⟩) v n, own _ ▸ z⟩
  obtain ⟨w, n, e⟩ := (X.map_eq (short k)).ge ((X.ker_eq (short (k + 1))).ge n)
  refine ⟨w, X.mono (fun a => (hC k a).trans_le ?_) n, ?_⟩
  · rw [add_assoc]; exact Submodule.map_le_iff_le_comap.2 (st (range k) _)
  · rw [Folds.d_e, ← own k, show X.T (d k).own • w = _ from e, smul_smul, Folds.e_mul_e]

end Lifted
end FormsAsCovers.Near.Lift
