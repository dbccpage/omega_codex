import Gln.GaussianModel.SteinbergForms.FactorTheorem.Defs
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints
import Gln.GaussianModel.SteinbergForms.Variety.Copies

noncomputable section

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {U : Finset G} {c n : ℕ} {H : Set G}
  {w : Option (Fin c) × Fin 2 → Fin (n + 1) → Width} {α β ψ : Cell G} {b ε : ℝ} {le : (P → ℝ) → ℝ → Prop} {le' : (P' → ℝ) → ℝ → Prop}

theorem Uniformly.imp {p q} (h : Uniformly H p)
    (k : ∀ {U c n w α β ψ b ε}, (∀ t : Width, t.Pos → p U c n (t * w · ·) (t • α) (t • β) (t • ψ) b ε) → q U c n w α β ψ b ε) : Uniformly H q :=
  h |> Exists.imp fun _ => .imp fun _ => .imp_right fun h => h.mono fun _ h => h.mono fun _ => .imp fun _ => .imp_right <| .imp_right <| forall₂_imp fun _ _ =>
    .imp fun _ => .imp_right <| forall₂_imp fun _ _ => .imp fun _ => .imp_right fun h => h.mono fun _ => forall₂_imp fun _ _ => .imp fun _ =>
      .imp_right <| forall_imp fun _ => .imp fun _ => .imp_right <| .imp_right <| .imp_right fun h t p => k fun s q => by
        simpa only [Cell.scale_scale q, mul_assoc] using h _ (q.mul p)

theorem Uniformly.mono {p q} (h : Uniformly H p) (k : ∀ {U c n w α β ψ b ε}, p U c n w α β ψ b ε → q U c n w α β ψ b ε) : Uniformly H q :=
  h.imp fun h => k (by simpa using h 1 Width.pos_one)

theorem on_compl_iUnion {I : Type} [Fintype I] {Z : I → Set Site} {X : Ω.Sub Unit} (h : ∀ i, On (Z i)ᶜ X) : On (⋃ i, Z i)ᶜ X := by
  simpa using sup_induction (s := univ) (f := Z) (p := fun Z => On Zᶜ X) (by simpa using on_univ X)
    (fun _ a _ b => On.mono (On.inter a b) (Set.compl_union ..).ge) fun i _ => h i

namespace Form

variable {Φ : Form Ω P U c n} {Ψ : Form Ω' P' U c n}

theorem space_le (Φ : Form Ω P U c n) (j i) : Φ.space i ≤ (Φ.T j i).space := inf_le (mem_univ j)

variable (Φ) in
structure LiesOn (A : Set Site) : Prop where
  T (j i) : (Φ.T j i).sites ⊆ A
  R (a i) : On A (Φ.R a i)
  image (a i) : On A (Φ.image a i)
  B : On A Φ.B

variable (Φ) in
theorem eventually_liesOn : ∀ᶠ A in Site.large, Φ.LiesOn A := by
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun i => Site.eventually_subset (Φ.T j i).countable,
    eventually_all.2 fun a => eventually_all.2 fun i => eventually_on (Φ.R a i),
    eventually_all.2 fun a => eventually_all.2 fun i => eventually_on (Φ.image a i), eventually_on Φ.B] with _ using .mk

variable (Φ Ψ) in
structure Maps (φ : Emb Ω Ω') (g : Equiv.Perm Site) (pt : P → P') : Prop where
  on {A} {X : Ω.Sub Unit} : On A X → On (g '' A) (φ X)
  width (j i) : (Ψ.T j i).width = (Φ.T j i).width
  sites (j i) : (Ψ.T j i).sites = g '' (Φ.T j i).sites
  space (j i) : (Ψ.T j i).space = φ (Φ.T j i).space
  K (j i x ψ) : (Ψ.T j i).K (pt x) ψ = φ ((Φ.T j i).K x ψ)
  R (a i) : Ψ.R a i = φ (Φ.R a i) := by intros; rfl
  image (a i) : Ψ.image a i = φ (Φ.image a i) := by intros; rfl
  B : Ψ.B = φ Φ.B := by rfl

namespace Maps

variable {φ : Emb Ω Ω'} {g : Equiv.Perm Site} {pt : P → P'} (h : Φ.Maps Ψ φ g pt)

include h

theorem space_eq (i) : Ψ.space i = φ (Φ.space i) := by simp only [Form.space, h.space, Hom.map_finsetInf]

theorem jetActionDefectLeak_pt (a i k x) : Ψ.jetActionDefectLeak α β a i k (pt x) = Φ.jetActionDefectLeak α β a i k x := by
  simp only [Form.jetActionDefectLeak, h.K, h.R, ← φ.excess_hom_eq, Hom.map_relImage, Lax.map_pi, Hom.map_sup]

theorem spill (x) : Ψ.spill β ψ (pt x) = Φ.spill β ψ x := by
  simp only [Form.spill, h.K, h.B, h.image, h.space_eq, ← φ.excess_hom_eq (_ ⊓ _), Hom.map_inf, Hom.map_sup, Hom.map_finsetSup]

theorem normal (k : Φ.Normal) : Ψ.Normal := fun j => by simpa only [h.space, Hom.map_finsetSup, Lax.map_top] using congr(φ $(k j))

theorem serves (s : Φ.Serves le w α β ψ b ε) (k : ∀ f r, le (fun x => f (pt x)) r → le' f r) : Ψ.Serves le' w α β ψ b ε where
  sites d i i' := by simpa only [h.sites, Set.disjoint_image_iff g.injective] using s.sites d i i'
  unit_eq j i i' := by
    have e i : (Ψ.T j i).unit = (Φ.T j i).unit := mul_right_cancel₀ (G.vol_pos (Φ.T j i).width_pos).ne' <| by
      rw [← Frame.rk_space, ← h.width, ← Frame.rk_space, h.space, φ.rk_eq]
    rw [e, e, s.unit_eq j i i']
  own a k i i' := by rw [h.space, h.space, s.own a k i i']
  on_B j i := by simpa only [h.B, h.sites, g.image_compl] using h.on (s.on_B j i)
  total a i := by rw [h.R, h.space_eq, ← φ.map_map, s.total, Lax.map_pow]
  into a i := by rw [h.R, h.space_eq, ← φ.map_map]; exact φ.mono (s.into a i)
  image_le a i := by rw [h.image, h.space_eq]; exact φ.mono (s.image_le a i)
  image_succ a i := by simpa only [h.image, h.R, Hom.map_relImage, Hom.map_map] using φ.mono (s.image_succ a i)
  width j i := (h.width j i).trans (s.width j i)
  le_rk := by simpa [h.B] using s.le_rk
  leak a i j := k _ _ (by simpa only [h.jetActionDefectLeak_pt] using s.leak a i j)
  spill := k _ _ (by simpa only [h.spill, unit, h.space_eq, h.width, φ.rk_eq] using s.spill)

end Maps

variable [Complete Ω] [Complete Ω'] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {v : S.Var}

namespace Over

theorem exists_ext (o : Φ.Over F) (e : S.Ext S') : ∃ Ψ, Φ.Maps Ψ e.emb.toEmb 1 e.pt ∧ Ψ.Over (e.ground F) :=
  have m j i := F.subset (o.mem j i)
  ⟨⟨fun j i => e.frame (Φ.T j i), fun a i => e.emb (Φ.R a i), fun a i => e.emb (Φ.image a i), e.emb Φ.B⟩,
    { on o := by simpa using e.emb.on o, width j i := e.width_eq (m j i), sites j i := by simp [e.sites_eq (m j i)]
      space j i := e.space_eq (m j i), K j i := e.K_eq (m j i) },
    fun j i => ⟨_, o.mem j i, rfl⟩, fun a i => ⟨_, o.R a i, rfl⟩, fun a i => ⟨_, o.image a i, rfl⟩, _, o.B, rfl⟩

theorem exists_move (o : Φ.Over F) (g) : ∃ Ψ, Φ.Maps Ψ (perm g) g id ∧ Ψ.Over F :=
  ⟨⟨fun j i => (Φ.T j i).move g, fun a i => perm g (Φ.R a i), fun a i => perm g (Φ.image a i), perm g Φ.B⟩,
    { on o := On.image o g, width _ _ := rfl, sites _ _ := rfl, space _ _ := rfl, K _ _ _ _ := rfl },
    fun j i => F.move_mem (o.mem j i) g, fun a i => F.const.perm_mem g (o.R a i), fun a i => F.const.perm_mem g (o.image a i), F.const.perm_mem g o.B⟩

theorem mono {F'} (o : Φ.Over F) (l : F.GroundFieldLe F') : Φ.Over F' :=
  ⟨fun j i => l.frames (o.mem j i), fun a i => l.const (o.R a i), fun a i => l.const (o.image a i), l.const o.B⟩

theorem tendsto_jetActionDefectLeak (o : Φ.Over v.toGround) (a i k) : Tendsto (Φ.jetActionDefectLeak α β a i k) S.generic (𝓝 (Φ.jetActionDefectLeak α β a i k v.pt)) :=
  v.tendsto_excess₂ (v.values_relImage (o.R a i) (Generation.tracks_pi fun _ => (v.values_K (o.mem ..) _).sup (v.values_K (o.mem ..) _)))
    (v.values_K (o.mem ..) _)

theorem tendsto_spill (o : Φ.Over v.toGround) : Tendsto (Φ.spill β ψ) S.generic (𝓝 (Φ.spill β ψ v.pt)) :=
  v.tendsto_excess₂ ((v.values_K (o.mem ..) _).inf (v.values_const (Class.inf _ (Class.finsetInf _ fun _ _ => v.const_space (o.mem ..)) o.B)))
    ((v.values_const (Class.finsetSup _ fun _ _ => o.image ..)).sup (v.values_K (o.mem ..) _))

theorem serves_pt (o : Φ.Over v.toGround) (s : Φ.Serves S.AtMost w α β ψ b ε) : Φ.Serves (· v.pt ≤ ·) w α β ψ b ε :=
  have k {f r} (t : Tendsto f S.generic (𝓝 (f v.pt))) (h : S.AtMost f r) : f v.pt ≤ r :=
    le_of_forall_gt_imp_ge_of_dense fun s l => le_of_tendsto_of_frequently t ((h s l).mono fun _ => le_of_lt)
  { s with leak a i j := k (o.tendsto_jetActionDefectLeak a i j) (s.leak a i j), spill := k o.tendsto_spill s.spill }

theorem serves_eventually [IsRich Ω] (o : Φ.Over F) (s : Φ.Serves S.AtMost w α β ψ b ε) :
    Φ.Serves (fun f r => ∀ s > r, ∀ᶠ x in S.generic, f x < s) w α β ψ b ε := by
  have k {f r a} (t : Tendsto f S.generic (𝓝 a)) (h : S.AtMost f r) (s) (l : s > r) := t.eventually_lt_const <| l.trans_le' <|
    le_of_forall_gt_imp_ge_of_dense fun s l => le_of_tendsto_of_frequently t ((h s l).mono fun _ => le_of_lt)
  obtain ⟨Ω', _, _, _, P', _, S', e, v, c, f, -⟩ := S.exists_var
  obtain ⟨Ψ, m, o⟩ := o.exists_ext e
  replace o := o.mono (F' := v.toGround) ⟨fun _ _ _ ⟨X, _, e⟩ => c ▸ ⟨X, trivial, e⟩, f ▸ (e.ground F).subset⟩
  exact { s with
    leak a i j := k (((o.tendsto_jetActionDefectLeak a i j).comp e.tendsto_generic).congr (m.jetActionDefectLeak_pt a i j)) (s.leak a i j)
    spill := k ((o.tendsto_spill.comp e.tendsto_generic).congr m.spill) s.spill }

end Over

variable [IsRich Ω]

theorem exists_down (full : S.IsFull) (m : ∀ j i, Φ.T j i ∈ S.frames) (s : Φ.Serves S.AtMost w α β ψ b ε) (j) : ∃ Ψ : Form Ω P U c n,
    (∀ j i, Ψ.T j i ∈ S.frames) ∧ Ψ.Serves S.AtMost w α β ψ b ε ∧ (univ.sup fun i => (Ψ.T j i).space) = ⊤ ∧ ∀ k ≠ j, Ψ.T k = Φ.T k := by
  obtain ⟨A, a, on⟩ := Site.exists_large Φ.eventually_liesOn
  let N := univ.sup fun i => (Φ.T j i).space
  have le i : (Φ.T j i).space ≤ N := le_sup (f := fun i => (Φ.T j i).space) (mem_univ i)
  have z := Set.countable_iUnion fun i => (Φ.T j i).countable
  obtain ⟨C, d⟩ := exists_cancel ((Φ.T j 0).space_ne_bot.bot_lt.trans_le (le 0)) z (Class.bot _)
    (Class.finsetSup _ fun i _ => On.mono (Φ.T j i).on_space (Set.subset_iUnion_of_subset i le_rfl)) a
  choose V copy unit sites term using fun i => Frame.IsCopy.exists_down C z (le i) (d.mono_right (on.T j i))
  have off {ι : Type} [Finite ι] {X : Ω.Sub ι} (o : On A X) := On.compl o d
  have ok k i x ψ := off (On.mono ((Φ.T k i).on_K x ψ) (on.T k i)); have os k i := off (On.mono (Φ.T k i).on_space (on.T k i))
  have or a i := off (on.R a i); have oi a i := off (on.image a i); have ob := off on.B
  have oz i : On C.newᶜ (Φ.space i) := Class.finsetInf _ fun _ _ => os ..
  have inf {ι : Type} [Finite ι] (X Y : Ω.Sub ι) := C.down_inf (X := X) (by simp) Y
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : Ω.Sub κ) := C.down_comap (X := X) (by simp) f
  have infs {ι I : Type} [Finite ι] (s : Finset I) (X : I → Ω.Sub ι) : C.down (s.inf X) = s.inf fun i => C.down (X i) :=
    apply_inf_eq_inf_comp _ inf C.down_top
  have sups {I : Type} (s : Finset I) {X : I → Ω.Sub Unit} (o : ∀ i, On C.newᶜ (X i)) (l : ∀ i, X i ≤ N) :
      C.down (s.sup X) = s.sup fun i => C.down (X i) := by
    induction s using cons_induction with
    | empty => simp
    | cons i s _ e => rw [sup_cons, sup_cons, C.down_sup (o i) (Class.finsetSup _ fun i _ => o i) (by simpa using l i), e]
  have lz i := (Φ.space_le j i).trans (le i); have li a i := (s.image_le a i).trans (lz i)
  have lr a i : Φ.R a i ≤ N.pow _ := fun x m => Lin.Sub.mem_pow.2 fun
    | .inl u => lz _ (by simpa using Lin.Sub.mem_pow.1 ((s.total a i).le (Lin.Sub.mem_map.2 ⟨x, m, rfl⟩)) u)
    | .inr _ => lz _ (s.into a i (Lin.Sub.mem_map.2 ⟨x, m, by ext; simp⟩))
  have rel a i {X} (o : On C.newᶜ X) : C.down ((Φ.R a i).relImage X) = (C.down (Φ.R a i)).relImage (C.down X) := by
    rw [relImage, C.down_map (Class.inf _ (Class.comap _ o) (or a i)) (inf_le_right.trans (lr a i)), inf, comap, relImage]
  have apart {k} (n : k ≠ j) i : Disjoint ((⋃ i, (Φ.T j i).sites) ∪ C.new) (Φ.T k i).sites :=
    (Set.disjoint_iUnion_left.2 fun _ => s.sites n.symm ..).union_left (d.mono_right (on.T k i))
  replace sites i := (sites i).trans (Set.union_eq_left.2 (Set.subset_union_of_subset_left (Set.subset_iUnion (fun i => (Φ.T j i).sites) i) _))
  have fb : On ((⋃ i, (Φ.T j i).sites) ∪ C.new)ᶜ Φ.B := On.mono (On.inter (on_compl_iUnion (s.on_B j)) ob) (Set.compl_union ..).ge
  obtain ⟨T, new, old⟩ : ∃ T : _ → _, T j = V ∧ ∀ k ≠ j, T k = Φ.T k := ⟨Function.update Φ.T j V, by simp +contextual⟩
  have key k i e : (T k i).term e = C.down ((Φ.T k i).term e) := by
    obtain rfl | n := eq_or_ne k j
    exacts [new ▸ term i e, old k n ▸ (C.down_off (On.compl ((Φ.T k i).on_term e) (apart n i))).symm]
  have K k i x ψ : (T k i).K x ψ = C.down ((Φ.T k i).K x ψ) := key k i (.K x ψ)
  have sp k i : (T k i).space = C.down (Φ.T k i).space := key k i .space
  have wd k i : (T k i).width = (Φ.T k i).width := by
    obtain rfl | n := eq_or_ne k j
    exacts [new ▸ (copy i).width, by rw [old k n]]
  let Ψ : Form Ω P U c n := ⟨T, fun a i => C.down (Φ.R a i), fun a i => C.down (Φ.image a i), Φ.B⟩
  have space i : Ψ.space i = C.down (Φ.space i) := by simp only [Form.space, infs, Ψ, sp]
  have scale {f f' : P → ℝ} {r} (h : S.AtMost f r) (l : ∀ x, f' x ≤ f x / (rk N - rk (⊥ : Ω.Sub Unit))) : S.AtMost f' (r / (rk N - rk (⊥ : Ω.Sub Unit))) :=
    fun s k => (h _ ((div_lt_iff₀ C.pos).1 k)).mono fun x h => (l x).trans_lt ((div_lt_iff₀ C.pos).2 h)
  refine ⟨Ψ, fun k i => ?_, ⟨⟨fun {k k'} n i i' => ?_, fun k i i' => ?_, fun a k i i' => ?_, fun k i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i => space i ▸ C.down_mono (s.image_le a i), fun a i => (C.down_mono (s.image_succ a i)).trans ?_⟩,
    fun k i => (wd k i).trans (s.width k i), s.le_rk, fun a i k => ?_, ?_⟩, ?_, old⟩
  · obtain rfl | n := eq_or_ne k j
    exacts [show T k i ∈ _ from new ▸ full _ (m k i) _ (copy i), show T k i ∈ _ from old k n ▸ m k i]
  · change Disjoint (T k i).sites (T k' i').sites
    obtain rfl | a := eq_or_ne k j
    · rw [new, sites, old _ n.symm]; exact apart n.symm _
    obtain rfl | b := eq_or_ne k' j
    · rw [new, sites, old _ n]; exact (apart n _).symm
    rw [old _ a, old _ b]; exact s.sites n ..
  · obtain rfl | n := eq_or_ne k j
    exacts [by simp only [Ψ, new, unit, s.unit_eq k i i'], by simp only [Ψ, old k n, s.unit_eq k i i']]
  · simp only [Ψ, sp, s.own a k i i']
  · obtain rfl | n := eq_or_ne k j
    exacts [by simpa only [Ψ, new, sites], by simpa only [Ψ, old k n] using s.on_B k i]
  · rw [space, ← C.down_map (or a i) (lr a i), s.total]; simp only [Lin.Sub.pow, inter, infs, comap]
  · rw [space, ← C.down_map (or a i) (lr a i)]; exact C.down_mono (s.into a i)
  · rw [rel a i (Class.map _ (oi ..)), C.down_map (oi ..) (by simpa using li ..)]
  · have o x := Class.pi _ fun u : U => Class.sup _ (ok (none, k) i.castSucc x β) (ok (some a, k) i.castSucc x (α.about u))
    refine zero_div (rk N - _) ▸ scale (s.leak a i k) fun x => le_trans (le_of_eq ?_) 
      (C.excess_down_le (Class.relImage _ (or a i) (o x)) (ok (none, k) i.succ x β))
    rw [rel a i (o x)]
    have sup (u : U) {k k'} : C.down ((Φ.T k i.castSucc).K x β ⊔ (Φ.T k' i.castSucc).K x (α.about u)) =
        C.down ((Φ.T k i.castSucc).K x β) ⊔ C.down ((Φ.T k' i.castSucc).K x (α.about u)) := by
      obtain rfl | a := eq_or_ne k j
      · exact C.down_sup (ok ..) (ok ..) (by simpa using (Frame.K_le ..).trans (le _))
      obtain rfl | b := eq_or_ne k' j
      · rw [sup_comm, C.down_sup (ok ..) (ok ..) (by simpa using (Frame.K_le ..).trans (le _)), sup_comm]
      have o {k} (n : k ≠ j) ψ := On.compl ((Φ.T k i.castSucc).on_K x ψ) (apart n _)
      rw [C.down_off (o a _), C.down_off (o b _), C.down_off (Class.sup _ (o a _) (o b _))]
    simp only [jetActionDefectLeak, Ψ, K, Lin.Sub.pi, inter, infs, comap, sup]
  · convert scale s.spill (f' := Ψ.spill β ψ) fun x => le_trans (le_of_eq ?_) (C.excess_down_le (by in_class) (by in_class)) using 1
    · rw [Form.unit, space, C.rk_down_of_le (oz _) (by simp) (by simpa using lz _)]
      simp only [Ψ, wd, Form.unit, rk_bot]; ring
    rw [C.down_sup (by in_class) (ok ..) (by simpa using (li · _)), sups _ (oi · _) (li · _)]
    simp only [spill, space, inf, C.down_off fb]; simp only [Ψ, K]
  · simp only [Ψ, sp, ← sups univ (os j) le]; simpa using C.down_source (κ := Unit)

end Form

end SteinbergForms.Twin

namespace SteinbergForms.Variety.Ground.HasForms

open GaussianFoundations GaussianFoundations.Galois Maass Twin

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {H : Set G} {F F' : S.Ground} {normal : Prop}

theorem mono (h : F.HasForms H normal) (l : F.GroundFieldLe F') : F'.HasForms H normal := Uniformly.mono h fun ⟨Φ, o, h⟩ => ⟨Φ, o.mono l, h⟩

theorem map (h : F.HasForms H normal) (e : S.Ext S') : (e.ground F).HasForms H normal := Uniformly.mono h fun ⟨_, o, n, s⟩ =>
  (o.exists_ext e).imp fun _ h => ⟨h.2, h.1.normal ∘ n, h.1.serves s fun _ _ h s l => e.tendsto_generic.frequently (h s l)⟩

variable [IsRich Ω]

theorem normalise (h : S.ground.HasForms H normal) (full : S.IsFull) : S.ground.HasForms H := Uniformly.mono h fun {U c n w α β ψ b ε} ⟨Φ, o, _, s⟩ => by
  have (J : Finset _) : ∃ Ψ : Form Ω P U c n, (∀ j i, Ψ.T j i ∈ S.frames) ∧ Ψ.Serves S.AtMost w α β ψ b ε ∧
      ∀ j ∈ J, (Finset.univ.sup fun i => (Ψ.T j i).space) = ⊤ := by
    induction J using Finset.cons_induction with
    | empty => exact ⟨Φ, o.mem, s, nofun⟩
    | cons j J n h =>
      obtain ⟨Φ, m, s, h⟩ := h
      obtain ⟨Ψ, m, s, new, old⟩ := Form.exists_down full m s j
      exact ⟨Ψ, m, s, (Finset.forall_mem_cons ..).2 ⟨new, fun k m => old k (ne_of_mem_of_not_mem m n) ▸ h k m⟩⟩
  obtain ⟨Ψ, m, s, h⟩ := this .univ
  exact ⟨Ψ, ⟨m, fun _ _ => trivial, fun _ _ => trivial, trivial⟩, fun _ j => h j (by simp), s⟩

theorem full (h : S.ground.HasForms H normal) : S.full.ground.HasForms H := ((h.map (.ofFull S)).mono (le_ground _)).normalise S.isFull_full

end SteinbergForms.Variety.Ground.HasForms
