import Gln.GaussianModel.SteinbergRankThree.Generation.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'}

variable (S) in
theorem Surface.tendsto_smul_of_tendsto {α : Type*} {l : Filter α} {g : α → G} {x : α → P} {g₀} (a : Tendsto g l (𝓝 g₀))
    (b : Tendsto x l S.generic) : Tendsto (fun i => g i • x i) l S.generic := fun s h => by
  obtain ⟨f, k, ε, p, h⟩ := S.exists_isMeet h
  have t := (k.tendsto.comp ((S.tendsto_smul_generic g₀).comp b)).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))
  obtain ⟨n, T, ψ, X, -, e⟩ := k
  obtain ⟨η, q, r⟩ := exists_pos_mul_lt (half_pos p) n
  have a : Tendsto (g · * g₀⁻¹) l (𝓝 1) := by simpa using a.mul_const g₀⁻¹
  rw [Filter.mem_map]
  filter_upwards [t, a.eventually (eventually_all.2 fun i => (T i).eventually_K_smul (ψ i) q)] with i t c
  have d : f (g i • x i) - f (g₀ • x i) ≤ n * η := by
    rw [e]; refine (le_abs_self _).trans ((GaussianFoundations.abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans ?_))
    simpa [block, smul_smul] using sum_le_sum (s := univ) fun j _ => (c j (g₀ • x i)).le
  exact h _ (by dsimp at t; linarith)

namespace CoordinateGeneration

variable {m j : ℕ} {t : Fin m → Test G} {x : P} {α : Fin m → Profile G} {A B E : Profile G} {F F' : Set (Frame Ω G P)} {w : ℝ} {H : Set G}
  {L M : Option (Fin m ⊕ Fin m) → Frame Ω G P}

variable (t x α A B M) in
abbrev KillsAll : Prop := Kills t x α A B (M none) (fun i => M (some (.inl i))) fun i => M (some (.inr i))

theorem isolates_iff : Isolates t F x E j w ↔ ∀ s > 0, ∀ M : Option (Fin m ⊕ Fin m) → Frame Ω G P, (∀ a, M a ∈ F) →
    (Pairwise fun a b => Disjoint (M a).sites (M b).sites) → (∀ a, (M (some a)).width = s * (t (a.elim id id)).width) → s * w ≤ (M none).width →
      KillsAll t x (fun i => s • (t i).profile) ((j * s) • E) (((j + 1) * s) • E) M := by
  refine forall₂_congr fun s _ => ⟨fun h M f d w => h _ _ _ ⟨f _, fun _ => ⟨f _, f _⟩, fun _ => ⟨w _, w _⟩, fun _ => ⟨d nofun, d nofun⟩, ?_⟩,
    fun h T₀ T T' c => h (Option.elim' T₀ (Sum.elim T T')) ?_ ?_ (Sum.rec (c.width · |>.1) (c.width · |>.2))⟩
  · rintro (a | a) (b | b) n <;> exact d ((Option.some_injective _).ne n)
  · rintro (_ | a | a); exacts [c.mem_root, (c.mem a).1, (c.mem a).2]
  · have r : ∀ a, Disjoint T₀.sites (Sum.elim T T' a).sites := Sum.rec (c.root · |>.1) (c.root · |>.2)
    rintro (_ | a) (_ | b) n; exacts [absurd rfl n, r b, (r a).symm, c.pairwise (by simpa using n)]

theorem KillsAll.copies [IsRich Ω] (h : KillsAll t x α A B L) (c : AreCopies L M ∅) : KillsAll t x α A B M := by
  refine c.le ?_ ?_ (fun v k => Lin.Sub.mem_pow.2 fun u => (?_ : _ ≤ joint M) (Lin.Sub.mem_pow.1 k u)) h
  · same_expr
  · same_expr
  refine inf_le_left.trans (Finset.le_inf ?_)
  rintro (_ | a | a) -
  exacts [inf_le_left, inf_le_right.trans (inf_le_of_le (mem_univ a) inf_le_left), inf_le_right.trans (inf_le_of_le (mem_univ a) inf_le_right)]

theorem KillsAll.ext (h : KillsAll t x α A B M) (e : S.Ext S') (f : ∀ a, M a ∈ S.frames) (d : ∀ a, Disjoint (M none).sites (M (some a)).sites) :
    KillsAll t (e.pt x) α A B fun a => e.frame (M a) := by
  simpa [Kills, e.space_eq (f _), e.K_eq (f _), e.D_eq (f _) (f _) (d _)] using e.emb.mono h

theorem Kills.generic (v : S.Var) {T₀ T T'} (r : T₀ ∈ v.frames) (f : ∀ i, T i ∈ v.frames) (f' : ∀ i, T' i ∈ v.frames)
    (d : ∀ i ψ, v.const (T₀.D (T' i) ψ)) (h : ∃ᶠ x in S.generic, Kills t x α A B T₀ T T') : Kills t v.pt α A B T₀ T T' := by
  have le {ι : Type} [Finite ι] {X X' : Ω.Sub ι} {Y Y'} (h : ∃ᶠ x in S.generic, Y x ≤ Y' x) (a : v.Values X Y) (b : v.Values X' Y') : X ≤ X' :=
    inf_eq_left.1 (dist_le_zero.1 (le_of_tendsto_of_frequently (v.tendsToType.tendsto_dist (a.inf b) a) (h.mono fun x l => by simpa)))
  have sup {ι : Type} [Finite ι] {X : Fin m → Ω.Sub ι} {Y : P → Fin m → _} (s : Finset _) (h : ∀ i, v.Values (X i) (Y · i)) :
      v.Values (s.sup X) fun x => s.sup (Y x) := by
    induction s using cons_induction with
    | empty => exact v.values_const v.const.bot
    | cons i s _ k => simpa only [sup_cons] using (h i).sup k
  have z := (v.values_const (v.const_space r)).inf
    (.finsetInf (fun i => (v.values_const (v.const_space (f i))).inf (v.values_const (v.const_space (f' i)))) univ)
  exact le h (.finsetInf (fun _ => (z.inf (v.values_K r _)).comap _) _)
    (.sup (sup _ fun _ => .map (.finsetInf (fun _ => (z.inf (v.values_K r _)).comap _) _) _)
      (.finsetInf (fun _ => .comap (sup _ fun i => (z.inf (v.values_K (f i) _)).sup (z.inf (v.values_const (d i _)))) _) _))

namespace Isolates

theorem anti (h : Isolates t F x E j w) (l : F' ⊆ F) : Isolates t F' x E j w :=
  isolates_iff.2 fun s p M f => isolates_iff.1 h s p M fun a => l (f a)

theorem copies [IsRich Ω] (h : Isolates t F x E j w) (move : ∀ T ∈ F, ∀ g, T.move g ∈ F) (l : ∀ U ∈ F', ∃ T ∈ F, T.IsCopy U) :
    Isolates t F' x E j w := isolates_iff.2 fun s p M f d w w₀ => by
  choose L f c using fun a => l _ (f a)
  obtain ⟨g, k, -⟩ := exists_copies (Option (Fin m ⊕ Fin m)) Set.countable_empty (Set.countable_iUnion fun a => (L a).countable)
    Set.countable_empty (by simp)
  have i (a) : g a '' (L a).sites ⊆ g a '' ⋃ a, (L a).sites := Set.image_mono (Set.subset_iUnion_of_subset a le_rfl)
  have r : AreCopies (fun a => (L a).move (g a)) M ∅ :=
    { copy a := (IsCopy.move ..).symm.trans (c a), left a b n := (k.pairwise n).mono (i a) (i b), right := d }
  exact (isolates_iff.1 h s p _ (fun a => move _ (f a) _) r.left (fun a => (c _).width.symm.trans (w a)) (w₀.trans_eq (c _).width)).copies r

theorem generic (e : S.Ext S') (v : S'.Var) (c : e.emb.range ≤ v.const) (l : v.frames ⊆ e.frame '' S.frames)
    (h : ∃ᶠ x in S.generic, Isolates t S.frames x E j w) : Isolates t v.frames v.pt E j w := isolates_iff.2 fun s p M f d w w₀ => by
  choose L k r using fun a => l (f a)
  obtain rfl := funext r
  simp only [e.sites_eq (k _), e.width_eq (k _)] at d w w₀
  exact .generic v (f _) (fun _ => f _) (fun _ => f _) (fun i ψ => c ⟨_, trivial, (e.D_eq (k _) (k _) (d (by simp)) ψ).symm⟩)
    (e.tendsto_generic.frequently (h.mono fun x h => (isolates_iff.1 h s p L k d w w₀).ext e k fun _ => d nofun))

end Isolates

theorem HasTests.anti (h : HasTests F H x) (l : F' ⊆ F) : HasTests F' H x := fun W =>
  have ⟨m, t, E, a, b, h⟩ := h W; ⟨m, t, E, a, b, fun j => (h j).imp fun _ h => h.anti l⟩

theorem HasTests.copies [IsRich Ω] (h : HasTests F H x) (move : ∀ T ∈ F, ∀ g, T.move g ∈ F) (l : ∀ U ∈ F', ∃ T ∈ F, T.IsCopy U) :
    HasTests F' H x := fun W => have ⟨m, t, E, a, b, h⟩ := h W; ⟨m, t, E, a, b, fun j => (h j).imp fun _ h => h.copies move l⟩

end CoordinateGeneration
end SteinbergRankThree
