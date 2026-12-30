import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ThickRoundingOfGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SubmoduleFromGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.SubmoduleLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Inner.Folding (fresh)
open Products (GradedSubmodules)
variable {P F ρ τ α β κ : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] [Fintype τ] [DecidableEq τ] [Fintype α] [Fintype β] [Fintype κ] {d : ℕ} {X : Model P d} {Y : X.Over}
  {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] {K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)}
  {S : Set Site} {g o u : Deg H} {x : α → α → Matrix ρ ρ Y.flat.Fn} {out : α} {M : Y.Mod H} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {R : GradedSubmodules M} {J : Lim M V} (big : X.IsBig H)
  (taut : IsTaut M) (fills : ∀ a, J.Fills (R.1 a) (K a)) {deg : τ → Deg H} (σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o deg)
include big taut fills

theorem excess_rows {rows : ρ → Deg H} (k : IsSystem S K rows u x) {a : β → Deg H} {b : κ → Deg H} {s} (m : IsNear a b s) :
    excess (V := σ.L.wide) (fun _ => ⊥) b ((nearSectionBlockMap σ.L.wide (fun _ => .id) a b s).range ⊔ .pi .univ (germ S (fun _ => ⊥) rows u x out g <| b ·)) =
      σ.w * excess K b ((nearSectionBlockMap V (fun _ => .id) a b s).range ⊔ .pi .univ (germ S K rows u x out g <| b ·)) := by
  have := σ.taut.space
  obtain ⟨⟨Q, rfl, h⟩, γ, t, near, e⟩ := And.intro (exists_projections big taut fills σ) (exists_solutionSpan S rows u x out g a b m)
  rw [e V Q]
  exact (e σ.L.wide fun _ => .id).trans (h (fun j => Sum.rec (fun _ => k.near ..) fun _ => zero_mem _) near)

end FormsAsCovers.Summit.Prime.Ends

namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Prime.Ends
open Products.Rough (HasLengths ex)
open Products (GradedSubmodules)
open Fibres.Finer (Mirrors)
open Fibres.Finer.FibreRefinement (leftMap)
open scoped NNReal
variable {P α β : Type} [Fintype α] [Fintype β] [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {V V' : Wide Y H}
  {K Z : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)} {Z' : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V'.obj a)} {J : Site ↪ Site} {S : Set Site} {w : ℝ}

variable (S Z) in
def KeptOff : Prop := ∀ ⦃a b : Deg H⦄ ⦃t⦄, t ∈ Y.wideSec ↑(b - a) → Lies Sᶜ t → Z a ≤ (Z b).comap (nearSectionMul V a b t)

theorem left_eq (s) : Fibres.Finer.FibreRefinement.left Y J s = QuaternionForms.move J (Y.steady s) :=
  (congrArg Y.steady (funext fun n => QuaternionForms.map_move _ (fun s : Y.Ring => s n) (fun _ _ => rfl) s)).symm.trans (QuaternionForms.map_move _ Y.steady (fun γ s => Prime.Yoneda.seq_smul γ fun _ => s) s)

theorem move_wide {D} {s : Y.flat.Fn} (m : s ∈ Y.wideSec D) : QuaternionForms.move J s ∈ Y.wideSec D :=
  let ⟨γ, e⟩ := exists_move_eq J s; e ▸ (Robustness.Link.Wide.hasSwaps Y).copy γ m

theorem move_off (off : ∀ t, J t ∉ S) (s : Y.flat.Fn) : Lies Sᶜ (QuaternionForms.move J s) := (lies_move J (Nominal.lies s)).mono (Set.image_subset_iff.2 fun t _ => off t)

theorem act_left {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : (((leftMap Y H J).res V).act a b (Y.all.of (b - a) s)).hom = nearSectionMul V a b (QuaternionForms.move J (Y.steady s)) := by
  rw [(leftMap Y H J).res_act _ m, ← left_eq]; rfl

def KeptOff.subs (k : KeptOff Z S) (off : ∀ t, J t ∉ S) : GradedSubmodules ((leftMap Y H J).res V) := ⟨Z, fun a b x => by
  obtain ⟨s, m, e⟩ := Tests.Filtration.exists_of (DirectSum.decompose (Y.all.deg H) x (b - a)).2
  rw [← GrMod.act_decompose, ← e, act_left m]; exact k (move_wide (Model.Over.steady_mem m)) (move_off off _)⟩

def KeptOff.evens (k : KeptOff Z (TestsBoundedBy.odd '' S)) : Generic.Part ((toEvens Y H).res V) := ⟨Z, fun a b x m => by
  replace m := Tests.Filtration.exists_of m
  obtain ⟨s, m, rfl⟩ := m
  rw [(toEvens Y H).res_act _ m]; exact k (move_wide (J := TestsBoundedBy.even) m)
    (move_off (J := TestsBoundedBy.even) (S := TestsBoundedBy.odd '' S) (fun t ⟨u, _, e⟩ => TestsBoundedBy.even_ne_odd t u e.symm) _)⟩

variable [∀ a, IsLat Y.flat.C (V.obj a)] [∀ a, IsLat Y.flat.C (V'.obj a)]

variable (Z J) in
def rankMod (a : α → Deg H) (b : β → Deg H) (s : β → α → Y.flat.Fn) : ℝ := ex (nearSectionBlockMap V (fun _ => .id) a b (QuaternionForms.move J <| s · ·)).range (.pi .univ (Z <| b ·))

variable (Z Z' J w) in
def Copies : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring}, (∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) →
  rankMod Z' J a b (Y.steady <| s · ·) = w * rankMod Z TestsBoundedBy.even a b (Y.steady <| s · ·)

theorem gauge_res {ring mem} (T U : Generic.Part ((⟨.id _, ring, mem⟩ : Y.all.Map Y.wide H H).res V)) (top : ∀ a, T.row a = ⊤) (a : α → Deg H) (b : β → Deg H) {s : α → β → Y.Ring}
    (m : ∀ i j, s i j ∈ Y.all.sec ↑(b j - a i)) : Grand.ParametrisedFamilies.gauge _ (Generic.matrix (T.mod U) a b fun i j => Y.all.of (b j - a i) (s i j)).range ⊥ =
      .ofReal (ex (nearSectionBlockMap V (fun _ => .id) a b fun j i => ring (s i j)).range (.pi .univ (U.row <| b ·))) := by
  have : HasLengths ((⟨.id _, ring, mem⟩ : Y.all.Map Y.wide H H).res V) := fun a => ⟨Products.Rk_finite (V := V.obj a) ⊤ ⊥⟩
  have same : Generic.matrix ((⟨.id _, ring, mem⟩ : Y.all.Map Y.wide H H).res V) a b (fun i j => Y.all.of (b j - a i) (s i j)) = nearSectionBlockMap V (fun _ => .id) a b fun j i => ring (s i j) :=
    LinearMap.ext fun v => funext fun j => (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (·.hom (v i)) (Tests.Filtration.Map.res_act ⟨.id _, ring, mem⟩ V (m i j))).trans (nearSectionBlockMap_apply V (fun _ => .id) a b (fun j i => ring (s i j)) v j).symm)
  rw [Fibres.Finer.FibreRefinement.gauge_mod T U a b fun _ _ => Tests.Filtration.of_mem ..]
  simp only [top, Submodule.pi_top, Submodule.map_top, same]

theorem rankMod_eq (le : K ≤ Z) (a : α → Deg H) (b : β → Deg H) (s) : 
    letI f (s : β → α → Y.flat.Fn) := excess K b ((nearSectionBlockMap V (fun _ => .id) a b (QuaternionForms.move J <| s · ·)).range ⊔ .pi .univ (Z <| b ·))
    rankMod Z J a b s = f s - f 0 := by
  have zero : nearSectionBlockMap V (fun _ => .id) a b (fun j i => QuaternionForms.move J ((0 : β → α → Y.flat.Fn) j i)) = 0 := LinearMap.ext fun v => funext fun r => by
    simp [nearSectionBlockMap_apply, show QuaternionForms.move J (0 : Y.flat.Fn) = 0 from (moveHom J).map_zero,
      show ∀ a b, nearSectionMul V a b 0 = 0 from fun a b => by simpa using wideMul_add (V := V) (a := a) (b := b) (zero_mem _) (zero_mem _)]
  replace le := Submodule.pi_mono (s := .univ) fun r _ => le (b r)
  beta_reduce; rw [zero, LinearMap.range_zero, bot_sup_eq]
  exact (Products.excess_eq_sup_bot_sub_bot ..).trans (Eq.trans (by ring) (congrArg₂ (· - ·) (Products.relLength_of_le₂ (le.trans le_sup_right)) (Products.relLength_of_le₂ le)).symm)

set_option maxHeartbeats 800000 in
theorem Copies.mirrors [NeZero d] {l o η ω} {T : Rounded Y l η ω} {x y c : ℝ≥0} {A U : Generic.Part (onEvenSites V)} {A' U' : Generic.Part ((leftMap Y H J).res V')}
    (h : Copies (V := V) (V' := V') U.row U'.row J w) (top : ∀ a, A.row a = ⊤) (top' : ∀ a, A'.row a = ⊤) (k : Mirrors T x A U o) (pos : 0 < c) (e : (c * x : ℝ) = y * w) :
    Mirrors (T.scale pos) y A' U' o := fun α β _ _ a b s m => by
  choose t sec eq using fun i j => Tests.Filtration.exists_of (F := Y.all) (show s i j ∈ Y.all.deg H (b j + o - (a i + o)) by simpa using m i j)
  have : ∀ a, IsLat Y.flat.C (((toEvens Y H).res V).obj a) := fun a => (inferInstance : IsLat Y.flat.C (V.obj a))
  have p := gauge_res (V := (toEvens Y H).res V) A U top (a · + o) (b · + o) sec
  have q := gauge_res (V := V') A' U' top' (a · + o) (b · + o) sec
  have same : nearSectionBlockMap ((toEvens Y H).res V) (fun _ => .id) (a · + o) (b · + o) (fun j i => Y.steady (t i j)) =
      nearSectionBlockMap V (fun _ => .id) (a · + o) (b · + o) fun j i => QuaternionForms.move TestsBoundedBy.even (Y.steady (t i j)) := by
    simp only [nearSectionBlockMap, nearSectionMul, (toEvens Y H).res_act V (Model.Over.steady_mem (sec _ _))]; rfl
  rw [funext₂ eq] at p q; rw [same] at p; simp only [left_eq] at q
  have key {u v : ENNReal} {r s : ℝ} (k : T.c * u = x * .ofReal r) (q : v = .ofReal s) (h : s = w * r) : (c * T.c : ℝ≥0) * u = y * v := by
    rw [ENNReal.coe_mul, mul_assoc, k, q, h]
    simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]; rw [← mul_assoc, e, mul_assoc]
  exact key ((k a b s m).trans (congrArg _ p)) q (h (a := (a · + o)) (b := (b · + o)) fun j i => sec i j)

variable {F Ω ρ : Type} [OpField F] [OpField Ω] [Fintype ρ] [DecidableEq ρ] [Consts Y.C F] [Serves Y.C F] {Ξ : Prime.Yoneda.Exchange Y.C F} {T : Prime.Yoneda.NearSectionPair H Ξ}
  {φ : F →ₒ Ω} {Γ : Prime.Yoneda.Standard Ξ φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Prime.Yoneda.Sites T A} {M : Y.Mod H} {R : GradedSubmodules M} {L : Lim M V} {E : Prime.Ends.Term Y H}
  {l : ρ → ℕ} {o : Deg H} {σ : Prime.Yoneda.Scaled (Y := Y) (GradedSubmodules.quot R) N o (l · • E.h)} (big : X.IsBig H) (taut : Model.Over.IsTaut M) (fills : ∀ a, L.Fills (R.1 a) (K a))
include big taut fills

theorem copies_whole : Copies (V' := σ.L.wide) K (fun _ => ⊥) J σ.w := fun {α β} _ _ a b t m => by
  replace m : Prime.Ends.IsNear a b (Y.steady <| t · ·) := fun j i => Model.Over.steady_mem (m j i)
  generalize (fun j i => Y.steady (t j i)) = s at m
  have wide := isWide big taut fills σ
  have none {V : Wide Y H} (K c) : germ (V := V) (ρ := Empty) (α := Unit) ∅ K 0 0 0 () 0 c = K c := sup_eq_left.2 (iSup_le (·.1.1.elim))
  have key {s} (m : Prime.Ends.IsNear a b s) := excess_rows (S := ∅) (rows := (0 : Empty → Deg H)) (u := 0) (x := 0) (out := ()) (g := 0) (s := (QuaternionForms.move J <| s · ·)) big taut fills σ
    ⟨wide, Set.countable_empty, fun _ _ r => r.elim, fun _ _ r => r.elim⟩ fun j i => move_wide (m j i)
  simp only [none] at key
  have move {s} (m : Prime.Ends.IsNear a b s) := excess_move (S := ∅) (U := K) (J := J) (J' := TestsBoundedBy.even) wide (fun _ _ _ m _ => wide m) nofun nofun m
  have zero : Prime.Ends.IsNear (Y := Y) a b 0 := fun _ _ => zero_mem _
  rw [rankMod_eq le_rfl, rankMod_eq le_rfl]; beta_reduce at move ⊢
  rw [key m, key zero, move m, move zero, mul_sub]

variable [Prime.Yoneda.IsChain Y (l · • E.h)] {m γ : ℝ} {W : E.Twists σ m} {U : A.L.Sub Unit} {model} (G : W.Pinned K Γ U γ model)

theorem copies_shown (off : ∀ t, J t ∉ G.sites ∪ TestsBoundedBy.odd '' G.sites) (g) : Copies (V' := σ.L.wide) (G.germ K g) (G.shown g) J σ.w := fun {α β} _ _ a b t m => by
  replace m : Prime.Ends.IsNear a b (Y.steady <| t · ·) := fun j i => Model.Over.steady_mem (m j i)
  generalize (fun j i => Y.steady (t j i)) = s at m
  have wide := isWide big taut fills σ
  have key {s} (m : Prime.Ends.IsNear a b s) := (G.excess_shown (g := g) (s := (QuaternionForms.move J <| s · ·)) big taut fills (fun j i => move_wide (m j i))
    fun _ _ => move_off (fun t k => off t (.inl k)) _).trans (congrArg (σ.w * ·) (excess_move (J := J) (J' := TestsBoundedBy.even) wide (fun _ _ _ => (G.isSystem wide).keeps)
      (fun t k => off t (.inr k)) (fun t ⟨u, _, e⟩ => TestsBoundedBy.even_ne_odd t u e.symm) m))
  rw [rankMod_eq (K := fun _ => ⊥) fun _ => bot_le, rankMod_eq (K := K) (Z := G.germ K g) fun _ => le_sup_left]
  beta_reduce; rw [key m, key (s := 0) fun _ _ => zero_mem _, mul_sub]

end FormsAsCovers.Summit.Strong
