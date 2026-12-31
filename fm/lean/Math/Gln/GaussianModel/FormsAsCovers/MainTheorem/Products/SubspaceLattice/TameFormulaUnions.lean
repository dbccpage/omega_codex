import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.TameFormulas

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g g' : Point} {W : Stage F} {a δ : ι → Deg H}
  {N A : W.Sub} {I J : W.Part} {η : ℝ} {𝒟 𝒟' : Family W}

open Stage

abbrev Stage.plain (W : Stage F) : Family W := ⟨⊥, 0, fun _ _ => True, ⊥⟩

theorem Stage.frequently_image {l : W.Sub → W.Sub} (m : Monotone l) {p : W.Sub → Prop} (h : ∃ᶠ N in large I, p (l N)) : ∃ᶠ N in large (image m I), p N :=
  (tendsto_image m I).frequently h

theorem Stage.frequently_sup {p q r : W.Sub → Prop} (h : ∃ᶠ N in large I, p N) (k : ∃ᶠ N in large J, q N) (f : ∀ {N A}, p N → q A → r (N ⊔ A)) :
    ∃ᶠ N in large (I ⊔ J), r N := (Union.tendsto_sup tendsto_fst tendsto_snd).frequently ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ x => f x.1 x.2)

theorem Stage.frequently_principal {p : W.Sub → Prop} (h : p N) : ∃ᶠ N in large (.principal N), p N := by rwa [large_principal, frequently_pure]

section

variable {α β : Type} [Fintype α] [Fintype β] (s : ∀ n, System α β (W.M n))

def Stage.Sub.solve (N : α → W.Sub) (A : β → W.Sub) (i : α) : W.Sub := fun n => (s n).solve (N · n) (A · n) i

omit [Fintype β] in
theorem Stage.Sub.solve_mono {N N' A A'} (h : N ≤ N') (k : A ≤ A') (i) : Sub.solve s N A i ≤ Sub.solve s N' A' i :=
  fun n _ => Submodule.map_mono fun _ m => ⟨fun i => h i n _ (m.1 i), fun j => k j n _ (m.2 j)⟩

theorem Stage.tendsto_solve {γ : Type*} {l : Filter γ} {N : γ → α → W.Sub} {A : γ → β → W.Sub} {I : α → W.Part} {J : β → W.Part}
    (h : ∀ i, Tendsto (N · i) l (large (I i))) (k : ∀ j, Tendsto (A · j) l (large (J j))) (i) : Tendsto (fun x => Sub.solve s (N x) (A x) i) l (large (solve s I J i)) := by
  let U : W.Part := ⟨⟨{Z | ∃ N A, (∀ i, N i ∈ I i) ∧ (∀ j, A j ∈ J j) ∧ Z ≤ Sub.solve s N A i}, fun _ _ l ⟨N, A, a, b, c⟩ => ⟨N, A, a, b, l.trans c⟩⟩,
    ⟨⊥, ⊥, ⊥, fun i => (I i).bot_mem, fun j => (J j).bot_mem, bot_le⟩, fun _ ⟨N, A, a, b, c⟩ _ ⟨N', A', p, q, r⟩ =>
      ⟨_, ⟨N ⊔ N', A ⊔ A', fun i => Order.Ideal.sup_mem (a i) (p i), fun j => Order.Ideal.sup_mem (b j) (q j), le_rfl⟩,
        c.trans (Sub.solve_mono s le_sup_left le_sup_left i), r.trans (Sub.solve_mono s le_sup_right le_sup_right i)⟩⟩
  rw [show solve s I J i = U from eq_of_forall_ge_iff fun V => by
    simp only [solve, iSup_le_iff, Order.Ideal.principal_le_iff]
    exact ⟨fun h Z ⟨N, A, a, b, c⟩ => V.lower c (h (fun i => ⟨N i, a i⟩) fun j => ⟨A j, b j⟩),
      fun h N A => h (x := Sub.solve s (N · |>.1) (A · |>.1) i) ⟨(N · |>.1), (A · |>.1), (N · |>.2), (A · |>.2), le_rfl⟩⟩]
  simp only [tendsto_large] at h k ⊢
  exact ⟨((eventually_all.2 (h · |>.1)).and (eventually_all.2 (k · |>.1))).mono fun _ m => ⟨_, _, m.1, m.2, le_rfl⟩, fun _ ⟨N, A, a, b, c⟩ =>
    ((eventually_all.2 fun i => (h i).2 _ (a i)).and (eventually_all.2 fun j => (k j).2 _ (b j))).mono fun _ m => c.trans (Sub.solve_mono s m.1 m.2 i)⟩

omit [Fintype β] in
theorem Stage.solve_principal (N A i) : solve s (.principal <| N ·) (.principal <| A ·) i = .principal (Sub.solve s N A i) :=
  le_antisymm (iSup₂_le fun N A => Order.Ideal.principal_le_iff.2 (Sub.solve_mono s (N · |>.2) (A · |>.2) i))
    (le_iSup₂_of_le (fun i => ⟨N i, le_refl (N i)⟩) (fun j => ⟨A j, le_refl (A j)⟩) le_rfl)

end

def Stage.Part.IsTame (I : W.Part) (g : Point) : Prop := ∃ᶠ N : W.Sub in large I, N.IsTame g

namespace Stage.Part.IsTame

theorem map (h : I.IsTame g) (p : g.Pos) (u : W.Endo e) : (u.map I).IsTame (g + e) := frequently_image _ (h.mono fun _ k => k.push u p)

theorem span (h : I.IsTame g) (p : g.Pos) (e) : (Stage.span e I).IsTame (g + e) := frequently_iSup (·.sup · (p.add e)) fun _ => h.map p _

theorem excess_map_eq_comap_of_isTame (h : I.IsTame g) (k : J.IsTame (g + e)) (p : g.Pos) (u : W.Endo e) : exc (g + e) (u.map I) J = exc g I (u.comap J) :=
  tendsto_nhds_unique_of_frequently_eq (l := large I ×ˢ large J) (tendsto_excess_large ((tendsto_image ..).comp tendsto_fst) tendsto_snd _)
    (tendsto_excess_large tendsto_fst ((tendsto_image ..).comp tendsto_snd) g) ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ f => f.1.excess_principal_push_eq_pull f.2 u p)

theorem excess_endo_map_le_of_isTame (h : I.IsTame g) (k : J.IsTame g) (p : g.Pos) (u : W.Endo e) : exc (g + e) (u.map I) (u.map J) ≤ exc g I J :=
  (h.excess_map_eq_comap_of_isTame (k.map p u) p u).trans_le (excess_mono₂ le_rfl (u.gc.le_u_l J) g)

end Stage.Part.IsTame

namespace Family

theorem Has.pos (h : 𝒟.Has g) : g.Pos := fun i => (h i).pos

theorem Has.add (h : 𝒟.Has g) (e) : 𝒟.Has (g + e) := fun i => (h i).trans_le le_self_add

theorem Def.has (h : 𝒟.Def g I) : 𝒟.Has g := by
  induction h with
  | sSup n _ h => exact h _ n.some_mem
  | map _ _ _ h => exact h.add _
  | @solve _ _ _ _ _ _ _ _ i _ _ s _ _ h => simpa [s.zero.1] using h i
  | _ => assumption

theorem Def.iSup {κ : Sort*} [Nonempty κ] {I : κ → W.Part} (h : ∀ k, 𝒟.Def g (I k)) : 𝒟.Def g (⨆ k, I k) := .sSup (Set.range_nonempty I) (Set.forall_mem_range.2 h)

theorem Def.sup (h : 𝒟.Def g I) (k : 𝒟.Def g J) : 𝒟.Def g (I ⊔ J) := sup_eq_iSup I J ▸ .iSup (Bool.rec k h)

theorem Def.of_frequently (h : ∃ᶠ N in large I, 𝒟.Def g (.principal N)) : 𝒟.Def g I := by
  rw [Union.frequently_iff] at h
  convert Def.sSup (s := {J | 𝒟.Def g J ∧ J ≤ I}) (let ⟨_, m, _, k⟩ := h ⊥ I.bot_mem; ⟨_, k, Order.Ideal.principal_le_iff.2 m⟩) fun _ => And.left
  exact le_antisymm (fun _ m => let ⟨N, m, l, k⟩ := h _ m; le_sSup (s := {J | 𝒟.Def g J ∧ J ≤ I}) ⟨k, Order.Ideal.principal_le_iff.2 m⟩ l) (sSup_le fun _ => And.right)

theorem Def.span (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (z : e .slow = 0) : 𝒟.Def (g + e) (𝒟.span e I) := by
  rw [Family.span, Stage.span, iSup_sup]; exact .iSup fun x => h.map z (fine.scalar x)

theorem Def.imp (h : 𝒟.Def g I) (t : Point) (has : ∀ {g}, 𝒟.Has g → 𝒟'.Def (g + t) 𝒟.bot) (le : 𝒟'.base ≤ 𝒟.base) (op : ∀ {e} {u : W.Endo e}, 𝒟.Op u → 𝒟'.Op u)
    (atom : ∀ {g I}, 𝒟.Has g → 𝒟.Atom g I → 𝒟'.Def (g + t) (I ⊔ 𝒟.bot)) : 𝒟'.Def (g + t) I := by
  have key {g I} (p : 𝒟.Has g) (k : 𝒟'.Def (g + t) (I ⊔ 𝒟'.bot)) : 𝒟'.Def (g + t) (I ⊔ 𝒟.bot) := by
    simpa only [sup_assoc, sup_of_le_right (show 𝒟'.bot ≤ 𝒟.bot from Order.Ideal.principal_le_iff.2 le)] using k.sup (has p)
  induction h with
  | top p => exact .top (has p).has
  | bot p => exact has p
  | atom p k => exact atom p k
  | sSup n _ h => exact .sSup n h
  | inf _ _ h k => exact h.inf k
  | map z o k h => exact key (k.has.add _) (add_right_comm _ t _ ▸ h.map z (op o))
  | comap z o p _ h => exact .comap z (op o) (has p).has (add_right_comm _ _ t ▸ h)
  | solve s a b h k =>
    exact key (Def.solve s a b).has (.solve { s with op j i := (s.op j i).imp_right fun ⟨e, v, o, r⟩ => ⟨e, v, op o, r⟩ }
      (fun i => add_right_comm _ _ t ▸ h i) fun j => add_right_comm _ _ t ▸ k j)

theorem Def.add (h : 𝒟.Def g I) (t : Point) (atom : ∀ {g I}, 𝒟.Atom g I → 𝒟.Atom (g + t) I := by exact id) : 𝒟.Def (g + t) I :=
  h.imp t (fun p => .bot (p.add t)) le_rfl id fun p k => .atom (p.add t) (atom k)

variable (𝒟) in
inductive Formula : Point → W.Sub → Prop
  | top {g : Point} : 𝒟.Has g → Formula g ⊤
  | base {g : Point} : 𝒟.Has g → Formula g 𝒟.base
  | sup {g : Point} {N A : W.Sub} : Formula g N → Formula g A → Formula g (N ⊔ A)
  | inf {g : Point} {N A : W.Sub} : Formula g N → Formula g A → Formula g (N ⊓ A)
  | push {g e : Point} {N : W.Sub} {u : W.Endo e} : e .slow = 0 → 𝒟.Op u → Formula g N → Formula (g + e) (u.push N ⊔ 𝒟.base)
  | pull {g e : Point} {N : W.Sub} {u : W.Endo e} : e .slow = 0 → 𝒟.Op u → 𝒟.Has g → Formula (g + e) N → Formula g (u.pull N)
  | solve {α β : Type} [Fintype α] [Fintype β] {g : Point} {s i₀} {N : α → W.Sub} {A : β → W.Sub} {a : α → Point} {b : β → Point} : 𝒟.IsSystem s a b i₀ →
    (∀ i, Formula (g + a i) (N i)) → (∀ j, Formula (g + b j) (A j)) → Formula g (Sub.solve s N A i₀ ⊔ 𝒟.base)

theorem Formula.isDef (h : 𝒟.Formula g N) : 𝒟.Def g (.principal N) := by
  induction h with
  | top p => exact Order.Ideal.principal_top (P := W.Sub) ▸ .top p
  | base p => exact .bot p
  | sup _ _ h k => rw [principal_sup]; exact h.sup k
  | inf _ _ h k => rw [principal_inf]; exact h.inf k
  | push z o _ h => rw [principal_sup, ← Endo.map_principal]; exact h.map z o
  | pull z o p _ h => rw [← Endo.comap_principal]; exact h.comap z o p
  | solve s _ _ h k => rw [principal_sup, ← solve_principal]; exact .solve s h k

theorem Def.frequently (h : 𝒟.Def g I) (plain : 𝒟.Atom = ⊥ := by rfl) : ∃ᶠ N in large I, 𝒟.Formula g N := by
  induction h with
  | top p => exact Order.Ideal.principal_top (P := W.Sub) ▸ frequently_principal (.top p)
  | bot p => exact frequently_principal (.base p)
  | atom _ k => exact (plain ▸ k : (⊥ : Point → W.Part → Prop) _ _).elim
  | sSup n _ h => have := n.to_subtype; rw [sSup_eq_iSup']; exact frequently_iSup .sup fun I => h _ I.2
  | inf _ _ h k => exact (Union.tendsto_inf tendsto_fst tendsto_snd).frequently ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ x => x.1.inf x.2)
  | @map g e _ u z o _ h =>
    exact frequently_sup (p := fun N => 𝒟.Formula _ (N ⊔ 𝒟.base)) (frequently_image _ (h.mono fun _ => .push z o)) (frequently_principal (p := (_ = ·)) rfl) fun h e => e ▸ h
  | comap z o p _ h => exact frequently_image _ (h.mono fun _ => .pull z o p)
  | @solve _ _ _ _ g s I J i a b t _ _ h k =>
    refine frequently_sup (p := fun N => 𝒟.Formula _ (N ⊔ 𝒟.base)) ?_ (frequently_principal (p := (_ = ·)) rfl) fun h e => e ▸ h
    simp only [frequently_iff_neBot] at h k
    let l := (Filter.pi fun i => large (I i) ⊓ 𝓟 {N | 𝒟.Formula (g + a i) N}) ×ˢ Filter.pi fun j => large (J j) ⊓ 𝓟 {N | 𝒟.Formula (g + b j) N}
    have : l.NeBot := (pi_neBot.2 h).prod (pi_neBot.2 k)
    have a i := Filter.tendsto_inf.1 (show Tendsto _ l _ from (tendsto_eval_pi _ i).comp tendsto_fst)
    have b j := Filter.tendsto_inf.1 (show Tendsto _ l _ from (tendsto_eval_pi _ j).comp tendsto_snd)
    exact (tendsto_solve s (a · |>.1) (b · |>.1) i).frequently (((eventually_all.2 fun i => tendsto_principal.1 (a i).2).and
      (eventually_all.2 fun j => tendsto_principal.1 (b j).2)).frequently.mono fun _ m => .solve t m.1 m.2)

theorem Formula.eventually (h : 𝒟.Formula g N) : ∀ᶠ θ : ℝ in 𝓝 0, ∀ g' : Point, (∀ i ≠ .slow, g i ≤ g' i + θ) → 𝒟.low .slow < g' .slow → 𝒟.Formula g' N := by
  have has {g} (p : 𝒟.Has g) : ∀ᶠ θ : ℝ in 𝓝 0, ∀ g' : Point, (∀ i ≠ .slow, g i ≤ g' i + θ) → 𝒟.low .slow < g' .slow → 𝒟.Has g' :=
    (eventually_all.2 fun i => eventually_lt_nhds (sub_pos.2 (NNRat.cast_lt (K := ℝ) |>.2 (p i)))).mono fun _ l _ k s i =>
      if n : i = .slow then n ▸ s else NNRat.cast_lt (K := ℝ) |>.1 (by linarith [l i, k i n])
  have up {g g' : Point} {θ : ℝ} (e : Point) (k : ∀ i ≠ .slow, g i ≤ g' i + θ) : ∀ i ≠ .slow, (g + e) i ≤ (g' + e) i + θ := fun i n => by simp; linarith [k i n]
  induction h with
  | top p => exact (has p).mono fun _ h _ a b => .top (h _ a b)
  | base p => exact (has p).mono fun _ h _ a b => .base (h _ a b)
  | sup _ _ h k => exact (h.and k).mono fun _ h _ a b => (h.1 _ a b).sup (h.2 _ a b)
  | inf _ _ h k => exact (h.and k).mono fun _ h _ a b => (h.1 _ a b).inf (h.2 _ a b)
  | @push g e _ _ z o f h =>
    filter_upwards [h, eventually_all.2 fun i => eventually_lt_nhds (NNRat.cast_pos (K := ℝ) |>.2 (f.isDef.has.pos i))] with θ h l g' a b
    obtain ⟨g', rfl⟩ := exists_add_of_le (a := e) (b := g') fun i => if n : i = .slow then by simp [n, z] else NNRat.cast_le (K := ℝ) |>.1 (by
      have := a i n; simp at this; linarith [l i])
    exact add_comm g' e ▸ (h g' (fun i n => by have := a i n; simp at this; linarith) (by simpa [z] using b)).push z o
  | pull z o p _ h => exact (h.and (has p)).mono fun _ h _ a b => .pull z o (h.2 _ a b) (h.1 _ (up _ a) (b.trans_le le_self_add))
  | solve s _ _ h k =>
    exact ((eventually_all.2 h).and (eventually_all.2 k)).mono fun _ h _ a b =>
      .solve s (fun i => h.1 i _ (up _ a) (b.trans_le le_self_add)) fun j => h.2 j _ (up _ a) (b.trans_le le_self_add)

theorem Formula.move (h : 𝒟.Formula g N) (l : ∀ i ≠ .slow, g i ≤ g' i) (s : 𝒟.low .slow < g' .slow) : 𝒟.Formula g' N := h.eventually.self_of_nhds g' (by simpa) s

theorem Formula.add (h : 𝒟.Formula g N) (e) : 𝒟.Formula (g + e) N := h.move (fun _ _ => le_self_add) (h.isDef.has.add e _)

theorem Def.bot_le (h : 𝒟.Def g I) (fine : 𝒟.IsFine) : 𝒟.bot ≤ I := by
  induction h with
  | top => exact le_top
  | bot => exact le_rfl
  | sSup n _ h => exact le_sSup_of_le n.some_mem (h _ n.some_mem)
  | inf _ _ h k => exact le_inf h k
  | @comap _ _ _ u _ o _ _ h => exact u.gc.le_u ((u.map_principal _).trans_le (le_trans (Order.Ideal.principal_le_iff.2 (fine.keeps o)) h))
  | _ => exact le_sup_right

namespace Formula

theorem onto (h : W.plain.Formula g N) {κ : Type} [Fintype κ] {x : κ → W.Central δ} {t} (top : ∀ {g : Point} {a}, g.Pos → g .slow = t → F.Near g a → Onto x a ⊤ ∧ Into x a ⊥)
    (s : g .slow = t) (n : F.Near g a) : Onto x a N := by
  have into {g A a} (h : W.plain.Formula g A) s (n : F.Near g a) (k : ∀ {a}, g .slow = t → F.Near g a → Onto x a A) := (k s n).into (top h.isDef.has s n).2
  induction h generalizing a with
  | top p => exact (top p s n).1
  | base => exact .bot
  | sup _ _ h k => exact (h s n).sup (k s n)
  | inf _ f h k => exact (h s n).inf (into f s n k)
  | @push _ _ _ u z _ _ h => exact .sup (sub_add_cancel a u.shift ▸ (h (by simpa [z] using s) (n.add u.near.neg).congr).push u) .bot
  | @pull _ _ _ u z _ p f h => exact (top p s n).1.pull (into f (by simpa [z]) (n.near_add u.near) h)
  | solve y _ f h k =>
    exact .sup (.solve y.zero.2 (fun i => h i (by simpa [(y.left i).1]) (n.near_add (y.left i).2))
      fun j => into (f j) (by simpa [(y.right j).1]) (n.near_add (y.right j).2) (k j)) .bot

theorem isTame (h : W.plain.Formula g N) : N.IsTame g :=
  Sub.isTame_of_onto h.isDef.has fun _ _ x t c u => h.onto (fun p _ n => ⟨x.onto_top t c u p n, x.into_bot t c u p n⟩) rfl

theorem slow_onto (h : W.plain.Formula g N) (k) : Onto (fun l => (W.slowUnit (g .slow) k l).central) (F.deg g) N :=
  h.onto (fun p s n => ⟨slow_onto_top k p s n, slow_into_bot k p s n⟩) rfl (F.near_deg g)

theorem size_slow (h : W.plain.Formula g N) (k : ℕ) : N.size (g + Dir.slow.by (k * g .slow)) = (k + 1) * N.size g := by
  simpa [sub_eq_zero] using tendsto_nhds_unique (((h.add _).isTame ((F.near_deg g).near_add (F.near_deg _))).sub ((N.tendsto_size g).const_mul _))
    ((h.slow_onto k).tendsto (slow_into_bot k h.isDef.has rfl (F.near_deg g)))

theorem sits_slow (h : W.plain.Formula g N) (k : ℕ) : Sits (g + Dir.slow.by (k * g .slow)) (.principal N) (Stage.span (Dir.slow.by (k * g .slow)) (.principal N)) := by
  have := h.slow_onto k
  rw [Onto, show F.deg g + F.deg _ = _ from funext fun n => (F.deg_add ..).symm] at this
  refine Sits.mono (tendsto_nhds_unique (tendsto_excess₂ ..) this).le le_rfl (Order.Ideal.principal_le_iff.2 ?_)
  rw [← Finset.sup_univ_eq_iSup, Order.Ideal.finsetSup_mem_iff]
  exact fun l _ => map_le_span (W.slowUnit _ k l) _ (mem_image _ (le_refl N))

end Formula

theorem Def.isTame (h : 𝒟.Def g I) (fine : 𝒟.IsFine) : ∃ᶠ N : W.Sub in large I, ∀ e, N.IsTame (g + e) := (fine.plain h).frequently.mono fun _ k e => (k.add e).isTame

theorem Def.tame (h : W.plain.Def g I) : I.IsTame g := h.frequently.mono fun _ => Formula.isTame

theorem Def.plain_map (h : W.plain.Def g I) (u : W.Endo e) (z : e .slow = 0 := by rfl) : W.plain.Def (g + e) (u.map I) := by simpa [Family.bot] using h.map (u := u) z trivial

theorem Def.excess_map_eq_comap_of_def (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (k : 𝒟.Def (g + e) J) (u : W.Endo e) : exc (g + e) (u.map I) J = exc g I (u.comap J) :=
  (fine.plain h).tame.excess_map_eq_comap_of_isTame (fine.plain k).tame h.has.pos u

end Family

end FormsAsCovers.Summit.Products.Lat
