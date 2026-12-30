import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.FarCountBounds
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.DirectImageMean
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.SheetOfGenerators

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub Sheets.Zeros
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Theta (Config)

variable [SteinbergRankThree.Datum] {σ : Scale} {K L : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [World L] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦}
  {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {e : Maass.PPoint N.field K} {φ : Z} {x : Sheet N e φ 𝒦} {F : Fibre P}

variable (x) in
structure Sheet.FromLines : Prop where
  emb : ∃ f : PartialFieldEmb N.field K, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → f X = e X
  gen : ∃ (G : Type) (A : G → L.Sub Unit), (constants L).adjoin A = Θ.field ∧ ∀ g, Lines.Realisable (fun j => e (N.act (φ ^ j) (A g))) ∧
    ∀ (P : Power K 𝒦) (F : Fibre P), x.leg F (A g) = Lines.generic F fun j => e (N.act (φ ^ j) (A g))

theorem Sheet.Generated.fromLines {Z₀} {N₀ : Integers.Cover Θ Z₀} {e₀ : Maass.PPoint N₀.field K} {φ₀} {s : Sheet N₀ e₀ φ₀ 𝒦} (h : s.Generated)
    (base : N₀.field = Θ.field)
    (emb : ∃ f : PartialFieldEmb N.field K, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → f X = e X)
    (act : ∀ X : L.Sub Unit, Θ.field X → ∀ j : ℕ, e (N.act (φ ^ j) X) = e₀ (N₀.act (φ₀ ^ j) X))
    (leg : ∀ X : L.Sub Unit, Θ.field X → ∀ (P : Power K 𝒦) (F : Fibre P), x.leg F X = s.leg F X) : x.FromLines :=
  ⟨emb, h.imp fun _ => .imp fun A ⟨gen, k⟩ => ⟨gen.trans base, fun g => by
    have m : Θ.field (A g) := (gen.trans base).le ((constants L).adjoin_self A g)
    simpa only [act _ m, leg _ m] using k g⟩⟩

variable (x F) in
theorem Zeros.leg_neutral {ι : Type} [Finite ι] {X : L.Sub ι} (h : Neutral X) : x.leg F X = P.diag (e X) := by
  have m := N.act.constants_le h
  have t := x.type F (e X) m
  simp only [N.act.const _ h, inf_idem, tendsto_const_nhds_iff] at t
  exact (eq_of_le_of_rk_le inf_le_right (by rw [← t, e.rk_eq m, (x.leg F).rk_eq m])).symm.trans (eq_of_le_of_rk_le inf_le_left (by simp [← t]))

theorem Zeros.exists_step {f : ℝ → ℝ} (m : ∀ t, f t ∈ Set.Icc 0 1) {a b ε : ℝ} (l : a < b) (p : 0 < ε) : ∃ s t, a < s ∧ s < t ∧ t < b ∧ f t < f s + ε := by
  obtain ⟨u, mono, mem, -⟩ := exists_seq_strictMono_tendsto' l
  by_contra! no
  have (n : ℕ) : n * ε ≤ f (u n) := by
    induction n with
    | zero => simpa using (m _).1
    | succ n h => push_cast; linarith [no _ _ (mem n).1 (mono n.lt_add_one) (mem _).2]
  obtain ⟨n, h⟩ := exists_lt_nsmul p 1
  linarith [this n, (m (u n)).2, nsmul_eq_mul n ε]

variable [Large L] {J : Type} [Fintype J] {C : ℝ → Config P.V.K J} {c : ℝ → ℕ → Config K J}

theorem Sheet.FromLines.eventually_count_lt (h : x.FromLines) {a b r s : ℝ} (ab : a < b) (line : ∀ {u v}, a < u → u < v → v < b → F.Under (C u) (c v) ∧ F.Above (C v) (c u))
    {ι : J → Type} [∀ j, Finite (ι j)] (m : ∀ j, Mat (ι j) Unit) (Y : ∀ j, K.Sub (ι j)) {X : ∀ j, L.Sub (ι j)} (mem : ∀ j, N.field (X j))
    (le : ∀ t ∈ Set.Ioo a b, ((C t).count fun j => (P.diag (Y j) ⊓ x.leg F (X j)).map (m j)) ≤ r) (rs : r < s) :
    ∃ t ∈ Set.Ioo a b, ∀ᶠ n in atTop, ((c t n).count fun j => (Y j ⊓ e (N.act (φ ^ n) (X j))).map (m j)) < s := by
  obtain ⟨⟨e', emb⟩, G, A, gen, real⟩ := h
  obtain ⟨E, eq⟩ : ∃ E : ℕ → PartialFieldEmb N.field K, ∀ n {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → e (N.act (φ ^ n) X) = E n X :=
    ⟨fun n => e'.comp (N.act (φ ^ n)) fun _ _ _ => N.act.mem _, fun n _ _ _ k => (emb _ _ (N.act.mem _ k)).symm⟩
  simp only [eq, mem]
  obtain ⟨B, k, ε, p, mean⟩ := exists_of_mean m (P.diag <| Y ·) Y mem (sub_pos.2 rs)
  obtain ⟨u, w, au, uw, wb, l⟩ := exists_step (f := fun t => (C t).count (mixed m (P.diag <| Y ·) (x.leg F) B)) (fun _ => ⟨Config.count_nonneg .., Config.count_le_one ..⟩) ab p
  obtain ⟨v, uv, vw⟩ := exists_between uw
  refine ⟨v, ⟨au.trans uv, vw.trans wb⟩, (@mean (C u) (c v) (x.leg F) E (fun X k s l => ?_) ?_).mono fun n h => h.trans_le ?_⟩
  · unfold mixed; simpa only [eq, k] using eventually_lt_count (line au uv (vw.trans wb)).1 x m Y k l
  swap; · unfold mixed; linarith [le u ⟨au, uw.trans wb⟩]
  generalize (C u).count _ + ε = s at l ⊢
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * Fintype.card J)
  choose X' k' near using fun j => Metric.mem_closure_iff.1 (SubField.adjoin_iff_span.1 (gen.ge (k j))) δ pδ
  have mA (p : Equiv.Perm Site × G) : N.field (perm p.1 (A p.2)) := N.le (gen.le (by simp))
  have H (j) : N.field (X' j) ∧ ∀ ε > 0, Tracks F (mixed m (P.diag <| Y ·) (x.leg F) X' j) (fun n => mixed m Y (E n) X' j) ε := by
    obtain ⟨n, p, T, c, rep⟩ := Class.adjoin_iff_pi.1 (k' j)
    have mT := N.act.constants_le c
    have val {Ω : Lin} [Tensor Ω] (y : PartialFieldEmb N.field Ω) (Y : ∀ j, Ω.Sub (ι j)) : mixed m Y y X' j =
        ((y T ⊓ (Y j).comap .snd).relImage (.pi fun k => y (perm (p k).1 (A (p k).2)))).map (m j) := by
      rw [mixed, ← rep, y.map_relImage mT (N.field.pi (mA <| p ·)), y.map_pi (mA <| p ·)]
      congr 1; ext; simp [Lin.Sub.Rel]; grind
    refine ⟨rep ▸ Class.relImage _ mT (N.field.pi (mA <| p ·)), fun ε q => ?_⟩
    have mG (g) : N.field (A g) := by simpa using mA (1, g)
    convert tracks_relImage F (fun k => ((real (p k).2).1.copy F (p k).1).1) (e T ⊓ (Y j).comap .snd) (m j) q using 2 with i
    · rw [val, leg_neutral x F c]
      simp only [fun g π => ((real g).1.copy F π).2, (x.leg F).map_perm _ (mG _), (real _).2, Hom.map_inf, Hom.map_comap]
    · rw [val, ← eq _ mT, N.act.const _ c]
      simp only [(E i).map_perm _ (mG _), eq _ (mG _)]
  have d := Finset.sum_le_card_nsmul .univ _ _ fun j _ => (near j).le
  have u := abs_le.1 (dist_count_mixed m (C w) (P.diag <| Y ·) (x.leg F) (N.le <| k ·) (H · |>.1))
  rw [nsmul_eq_mul, Finset.card_univ] at d
  filter_upwards [Zeros.eventually_count_lt (s := s - Fintype.card J * δ) (Y := fun n => mixed m Y (E n) X') (line (au.trans uv) vw wb).2 (H · |>.2) (by linarith)] with n l
  linarith [(abs_le.1 (dist_count_mixed m (c v n) Y (E n) (N.le <| k ·) (H · |>.1))).2]

end SteinbergForms.Sheets
