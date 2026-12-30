import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.CoverFibres

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Products.Union

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {𝒟 : Lat.Family W} {p : Presented W}
  {g e t : Lat.Point} {σ : W.Endo e} {u : W.Endo t} {y : W.Scalar t} {A N : W.Sub} {τ : ℝ}

variable (σ u) in
def Swaps : Prop := ∀ N, σ.push (u.push N) = u.push (σ.push N)

theorem Swaps.pull (h : Swaps σ u) (N) : σ.pull (u.pull N) = u.pull (σ.pull N) :=
  eq_of_forall_le_iff fun A => by rw [← σ.gc_push, ← u.gc_push, ← u.gc_push, ← σ.gc_push, h]

theorem swaps_of (h : ∀ n, (σ.u n).Commutes (u.u n)) : Swaps σ u := fun N => eq_of_forall_ge_iff fun A => by
  rw [σ.gc_push, u.gc_push, u.gc_push, σ.gc_push]
  refine (congrArg (N ≤ ·) (funext fun n => GradedSubmodules.ext fun a => Submodule.ext fun v => ?_)).to_iff
  simp only [Endo.pull]
  rw [(u.u n).comap_apply rfl, (σ.u n).comap_apply (add_right_comm ..), (σ.u n).comap_apply rfl, (u.u n).comap_apply rfl]
  exact (congrArg (· ∈ (A n).1 _) (h n rfl rfl rfl v)).symm.to_iff

theorem swaps_scalar (σ : W.Endo e) (y : W.Scalar t) : Swaps σ y.endo := y.push_comm σ

theorem Swaps.keeps (h : Swaps σ u) : σ.push (u.push ⊤) ≤ u.push ⊤ := (h _).trans_le (u.gc_push.monotone_l le_top)

theorem Swaps.le_pull (h : Swaps σ u) (k : N ≤ σ.pull N) : u.pull N ≤ σ.pull (u.pull N) := (u.gc_push.monotone_u k).trans (h.pull N).ge

theorem base_le (h : ∀ i, Swaps σ (p.u i)) : p.base ≤ σ.pull p.base := Finset.sup_le fun _ m => σ.gc_push.le_u (le_sup_of_le m (h _).keeps)

theorem inf_push (u : W.Endo t) (l : A ≤ N) : (u.push ⊤ ⊔ A) ⊓ N = u.push (u.pull N) ⊔ A := funext fun n => GradedSubmodules.ext fun a => by
  simp only [Endo.pull, Endo.push, Pi.sup_apply, Pi.inf_apply, Pi.top_apply, GradedSubmodules.sup_apply, GradedSubmodules.inf_apply]
  rw [(u.u n).map_apply (sub_add_cancel ..), (u.u n).map_apply (sub_add_cancel ..), (u.u n).comap_apply (sub_add_cancel ..), Submodule.map_comap_eq, GradedSubmodules.top_apply, Submodule.map_top,
    sup_comm, sup_inf_assoc_of_le _ (l n a), sup_comm]

variable (𝒟 g A τ) in
def Seen : Prop := ∃ Y, 𝒟.Def g Y ∧ gap g ↓A Y ≤ τ

variable (𝒟 p y g τ) in
structure Framed : Prop where
  fine : 𝒟.IsFine
  linear : IsLinear g (p.ker ⊔ y.endo.push ⊤)
  low : W.plain.Def (g + p.e none) ↓(floor 𝒟 p y) ∧ Seen 𝒟 (g + p.e none) (floor 𝒟 p y) τ
  high : letI A := (p.u none).push ⊤ ⊔ (p.base ⊔ 𝒟.base); W.plain.Def (g + p.e none) ↓A ∧ Seen 𝒟 (g + p.e none) A τ
  ker : gap g ↓(p.ker ⊔ y.endo.push ⊤) ((p.u none).comap ↓(floor 𝒟 p y)) ≤ τ

theorem Near.framed {A A' Z Z'} (h : Near 𝒟 p g A Z τ) (k : Near 𝒟 p (g + t) A' Z' τ) (z : t .slow = 0) (l : y.endo.map A ≤ A') : Framed 𝒟 p (g + t) y (2 * τ) ∧
    ∀ ⦃N r⦄, Seen 𝒟 (g + t + p.e none) ((p.u none).push N ⊔ floor 𝒟 p y) r →
      ∃ Y, 𝒟.Def (g + t + p.e none) Y ∧ gap (g + t + p.e none) ((p.u none).map ↓N ⊔ (y.endo.map Z ⊔ A')) Y ≤ 2 * τ + r := by
  obtain ⟨a, b, c, e⟩ := h.lower k y z l
  refine ⟨⟨h.fine, isLinear (formula_fibre h.has y z), ⟨a, _, b, c⟩, ⟨k.definable_and_gap_push_top_le.1, _, k.right, k.definable_and_gap_push_top_le.2⟩, e⟩, fun N r => .imp fun Y => .imp_right fun near => (gap_trans ..).trans (add_le_add ?_ near)⟩
  grw [principal_sup, Endo.map_principal, gap_sup, gap_self, gap_comm, c, zero_add]

namespace Framed

variable (h : Framed 𝒟 p g y τ) (k : Framed 𝒟 p (g + e) y τ) (flat : e .slow = 0) (op : 𝒟.Op σ) (comm : ∀ i, Swaps σ (p.u i))

include h op comm

theorem bases_le : σ.push (p.base ⊔ 𝒟.base) ≤ floor 𝒟 p y := σ.gc_push.l_sup.trans_le (le_sup_of_le_right (sup_le_sup (σ.gc_push.l_le (base_le comm)) (h.fine.keeps op)))

include k flat

theorem kernel : Seen 𝒟 (g + p.e none) ((p.u none).push (σ.pull (p.ker ⊔ y.endo.push ⊤)) ⊔ floor 𝒟 p y) (4 * τ) := by
  obtain ⟨⟨I, i, low⟩, ⟨Z, z, high⟩, tame, J, j, next⟩ := And.intro h.low.2 (And.intro h.high.2 k.low)
  have pos := h.linear.pos; have back := (plain_comap tame k.linear.pos (p.u none) (p.slow _))
  have first := (gap_map_le (k.linear.pull pos σ flat).part (plain_comap back pos σ flat).tame pos (p.u none)).trans
    (σ.comap_principal _ ▸ (gap_comap_le k.linear.part back.tame pos σ).trans k.ker)
  rw [Endo.comap_principal, Endo.comap_principal, Endo.map_principal, Endo.map_principal, (comm none).pull] at first
  rw [add_right_comm] at tame j next
  have second := (gap_comap_le tame.tame (h.fine.plain j).tame (pos.add _) σ).trans next
  rw [Endo.comap_principal] at second
  refine ⟨Z ⊓ σ.comap J ⊔ I, (z.inf (j.comap flat op z.has)).sup i, ?_⟩
  have eq : (p.u none).push ((p.u none).pull (σ.pull (floor 𝒟 p y))) ⊔ floor 𝒟 p y = ((p.u none).push ⊤ ⊔ (p.base ⊔ 𝒟.base)) ⊓ σ.pull (floor 𝒟 p y) ⊔ floor 𝒟 p y := by
    rw [inf_push _ (σ.gc_push.le_u (h.bases_le op comm)), sup_assoc, sup_of_le_right (show p.base ⊔ 𝒟.base ≤ floor 𝒟 p y from le_sup_right)]
  grw [gap_trans _ _ ↓((p.u none).push ((p.u none).pull (σ.pull (floor 𝒟 p y))) ⊔ floor 𝒟 p y)]; nth_rw 2 [eq]
  simp only [principal_sup _ (floor 𝒟 p y), principal_inf]
  grw [gap_sup, gap_sup, gap_self, first, low, gap, excess_inf_inf_le₂, excess_inf_inf_le₂]
  unfold gap at high second; linarith only [high, second]

theorem image : Seen 𝒟 (g + e + p.e none) ((p.u none).push (σ.push ⊤) ⊔ floor 𝒟 p y) (2 * τ) := by
  obtain ⟨⟨tame, Z, z, high⟩, J, j, next⟩ := And.intro h.high k.low.2
  rw [add_right_comm] at j next ⊢
  refine ⟨_, z.map_sup h.fine flat op j, ?_⟩
  rw [← comm none, ← sup_of_le_right (h.bases_le op comm), ← sup_assoc, ← σ.gc_push.l_sup, principal_sup, ← Endo.map_principal]
  grw [gap_sup, next, gap_map_le tame.tame (h.fine.plain z).tame (h.linear.pos.add _), high, two_mul]

end Framed

variable (L : Leg ι) {N : ℕ → W.Sub} {K k : ℕ}

theorem push_fibre (σ : W.Endo e) (s) : σ.push (L.fibre ⊥ s) ≤ L.fibre ⊥ s := fun n => map_fibre (u := σ.u n) (Shifted.gc _).l_bot.le s

theorem push_big (σ : W.Endo e) : σ.push (L.big K k N) ⊔ L.fibre ⊥ (range (K + 1)) = L.big K k (σ.push <| N ·) := by
  rw [L.big_eq, L.big_eq, σ.gc_push.l_sup, sup_assoc, sup_of_le_right (push_fibre L σ _), apply_sup_eq_sup_comp σ.push (fun _ _ => σ.gc_push.l_sup) σ.gc_push.l_bot]
  exact congrArg (· ⊔ _) (Finset.sup_congr rfl fun j _ => swaps_of (u := L.embed W K k j) (fun n => (σ.u n).commutes_central ..) _)

variable {L}

theorem gap_image_big (h : L.Over g N) (lin : ∀ j, IsLinear g (N j)) (σ : W.Endo e) : gap (g + L.up (K + k) + e) ↓(σ.push ⊤ ⊔ L.big K k N) ↓(L.big K k (σ.push ⊤ ⊔ N ·)) ≤ 0 := by
  have pos := (lin 0).pos
  rw [show L.big K k (σ.push ⊤ ⊔ N ·) = _ from L.big_sup (N := (σ.push <| (⊤ : ℕ → W.Sub) ·)) (Z := N), ← push_big, sup_assoc, sup_of_le_right (L.big_eq.ge.trans' le_sup_right)]
  grw [principal_sup, principal_sup, gap_sup, gap_self, ← Endo.map_principal, ← Endo.map_principal,
    gap_map_le (IsLinear.top (pos.add _)).part ((h.mono (le_top (a := N))).isLinear (fun _ => .top pos) K k).part (pos.add _), h.gap_top, add_zero]

theorem gap_kernel_big (h : L.Over g N) (lin : ∀ j, IsLinear g (N j)) (keeps : ∀ j, N j ≤ σ.pull (N j)) : gap (g + L.up (K + k)) ↓(σ.pull (L.big K k N)) ↓(L.big K k (σ.pull <| N ·)) ≤ 0 := by
  have pos := (lin 0).pos
  have le : L.big K k (σ.pull <| N ·) ≤ σ.pull (L.big K k N) := σ.gc_push.le_u (le_sup_left.trans ((push_big L σ).trans_le (L.big_mono fun _ => σ.gc_push.l_u_le _)))
  have rank {g} {A : W.Sub} (k : IsLinear g A) : exc (g + e) ↓(σ.push ⊤) ↓A = exc g ↓⊤ ↓(σ.pull A) := by
    rw [← Endo.map_principal, (IsLinear.top k.pos).part.excess_map_eq_comap_of_isTame (k.add e).part k.pos, Endo.comap_principal]
  have size : exc (g + L.up (K + k)) ↓⊤ ↓(L.big K k (σ.pull <| N ·)) ≤ exc (g + L.up (K + k)) ↓⊤ ↓(σ.pull (L.big K k N)) := by
    rw [(h.mono keeps).excess_top_big_eq_sum, ← rank (h.isLinear lin K k), ← sum_congr rfl fun j _ => rank (lin j), ← (h.add e).excess_bigFibre_eq_sum K k fun _ => σ.push ⊤, add_right_comm, ← push_big (N := fun _ => ⊤), principal_sup]
    exact (excess_sup_left_le ..).trans (add_le_of_le_of_nonpos (excess_mono₂ (down_mono (σ.gc_push.monotone_l le_top)) le_rfl _) (excess_eq_zero_of_le (down_mono (L.big_eq.ge.trans' le_sup_right)) ..).le)
  rw [excess_eq_size_sub_size_of_le (down_mono le_top), excess_eq_size_sub_size_of_le (down_mono le_top)] at size
  rw [gap, excess_eq_zero_of_le (down_mono le), excess_eq_size_sub_size_of_le (down_mono le)]; linarith only [size]

end FormsAsCovers.Summit.Products.Steps
