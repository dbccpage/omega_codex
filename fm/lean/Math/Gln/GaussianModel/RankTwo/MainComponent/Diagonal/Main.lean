import Gln.GaussianModel.RankTwo.MainComponent.Diagonal.RowDivisibility
import Gln.GaussianModel.RankTwo.MainComponent.Lines.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Local.TensorCancellation

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I} {N V W : Fam K P I}
  {Y J : I → K.Mod Unit} {S : I → Set Site} {E : I → K.Sub Unit} {a a' b d d' k m n x y : ℝ}

theorem Run.eventually_of_forall {p : I → Grid K P G.Ω → Prop} (h : ∀ R : Run G 𝒰, ∀ᶠ j in R.l, p (R.i j) (R.C j)) : ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, p i C :=
  (elim (α := fun _ _ => Unit) (p := fun i C _ => p i C) fun R _ => h R).mono fun _ h => h.mono fun _ h => h ()

namespace Run.Divides
variable {R : Run G 𝒰} (h : R.Divides N Y k m)
include h

theorem times (o : N.IsSupportedOn S) (y : ∀ i, Lies (S i) (Y i)) (v : ∀ i, On (S i)ᶜ (E i)) (l : E ≤ V.source) (p : 0 < n)
    (e : ∀ᶠ i in 𝒰, rk (E i) * w (N.familySample i).rank = n * w ((N * V).familySample i).rank) : R.Divides (N * V) (fun i => Y i ⊓ lat (E i)) k m := by
  obtain ⟨r, f, t, u, i, a, b, F, h⟩ := h
  refine ⟨r, f, t, u, i, a, b, F, fun ε q => ?_⟩
  filter_upwards [h _ (div_pos q p), F, R.lies fun i => lat (E i), R.eventually (e.mono fun _ e => .of_forall fun _ => e)] with j ⟨w', h⟩ F off e
  have := o.lies (R.i j); have := y (R.i j); have := v (R.i j); have := lies_lat.1 off
  have ker (z) : On (S (R.i j)) (N.ker (R.i j) z) := Class.inf _ (o.source _) (o.kernel ..)
  have van (ω) := (R.C j).lies_van (ω := ω) (s := {r j}) (t := univ) (Θ := u + m) ker
  let X (ω) := opImage (f j ω) (Y (R.i j)) ⊓ sub (E (R.i j))
  let Z (ω) := (twist k (N.lat (R.i j)) ⊔ (R.C j).van (N.ker (R.i j)) ω {r j} univ (u + m)) ⊓ sub (E (R.i j))
  have wXZ : WithinEach X Z := w'.imp fun _ h ω => by simp only [X, Hom.map_inf, twist_sub]; exact inf_le_inf_right _ (h ω)
  have lX (ω) : opImage (f j ω) (Y (R.i j) ⊓ lat (E (R.i j))) ≤ X ω := le_inf (opImage_mono inf_le_left) (by grw [inf_le_right, (F ω).le off]; simp)
  have lZ (ω) : Z ω ≤ twist k ((N * V).lat (R.i j)) ⊔ (R.C j).van ((N * V).ker (R.i j)) ω {r j} univ (u + m) := by
    refine (sup_inf_sub_of_apart (by sites) (by sites [van ω])).trans_le (sup_le_sup ?_ (Grid.van_inf_sub _ this (by sites) fun z => ?_))
    · simp only [Fam.lat, twist_lat, Fam.mul_source, Hom.map_inf]; grw [l _, inf_right_comm]
    · grw [l _]; exact (inf_right_comm ..).trans_le (inf_le_inf_left _ le_sup_left)
  refine ⟨wXZ.mono lX lZ, (G.mean.mono (fun ω => len_mono (lX ω) (lZ ω) (wXZ.within ω)) (wXZ.mono lX lZ).bdd wXZ.bdd).trans ?_⟩
  have this (ω) : len (X ω) (Z ω) = _ := len_inf_sub_of_apart (by unfold opImage; sites [(F ω).on]) (by sites [van ω]) (w'.within ω)
  simp only [this, Weight.const_mul]
  refine (mul_le_mul_of_nonneg_left h (rk_nonneg _)).trans_eq ?_
  field_simp; linear_combination ε * (R.C j).μ / (R.C j).γ.ε * e

theorem lenLe (p : G.Plain 𝒰 N a b) (l : Y ≤ N.lat) (s : G.Seen 𝒰 N J k) (k₀ : 0 ≤ k) (m₀ : 0 ≤ m) :
    ∃ r : R.Row, (R.row N).LenLe (R.of (Y ⊔ J)) (R.van N (one r) ⊤ m) (∫ σ in 0..m, (σ + (b - k))⁺) := by
  obtain ⟨r, f, t, u, i, lt, mt, F, h⟩ := h
  have := p.snd_nonneg
  have l := of_mono (R := R) (sup_le l s.1)
  have h := (h.sup ((act_le_level F s.1 i).trans (p.divisible_row s k₀ (by linarith) r (R.long_cols _)))).mono (Y' := act f (R.of (Y ⊔ J)))
    (fun _ _ => opImage_sup.le) le_rfl
  refine ⟨r, (lenLe_of_determined l (monotone_line _) m₀ fun τ ⟨_, _⟩ => ?_).mono (le_inf le_rfl (l.trans lat_le_van)) le_rfl⟩
  obtain ⟨t', d, mt', lt'⟩ := exists_cols mt (posPart_nonneg (τ + (b - k)))
  obtain ⟨T, d', -, lT⟩ := exists_cols (x := τ + b) mt (by linarith)
  refine ⟨_, le_rfl, t', le_top, area_row (.of_le mt'), ((Near.of_le (inf_le_of_left_le l)).inf ?_).trans (p.near_row r lT)⟩
  refine LenLe.shorter (Y := act f (R.of (Y ⊔ J) ⊓ R.van N (one r) t' τ)) (Z := R.van N (one r) T (u + τ)) ?_
    ((F.and (R.on_ker N)).mono fun j h ω => (h.1 ω).divide h.2 (d' j).symm)
  refine (((((Near.of_le inf_le_left).act f).trans h).inf (.of_eventually ?_)).trans (p.near_row_tw (τ := u + τ) r
    ((lt'.sup lt d).weaken (by linarith [le_posPart (τ + (b - k))])) le_top (by linarith))).mono le_rfl (van_mono le_rfl le_top le_rfl)
  filter_upwards [F, R.on_ker N] with j F o ω
  rw [van_sup']
  exact le_inf ((opImage_mono inf_le_right).trans ((F ω).raises o)) ((opImage_mono (inf_le_of_left_le ((l j ω).trans (lat_le_ball _)))).trans ((F ω).vanishes o))

end Run.Divides

namespace Surface
variable {𝓢 : Surface K P}

theorem Has.near_van (h : 𝓢.Has 𝒰 N Y m k) (e : 𝓢.Even N.familySample) {R : Run 𝓢.grids 𝒰} {s : R.RowSet} {t : R.ColSet} (p : AtMost R.l s x) (q : AtMost R.l t y) :
    R.of Y ≼[R.grid N] R.van N s t m := fun ε ε₀ => by
  have := p.nonneg; have := q.nonneg
  filter_upwards [area_grid p q _ (lt_add_one _), R.lies Y, R.lies N.lat, R.on_ker N,
    R.eventually (((e.share_eq_zero_iff h.le).1 h.points (ε / (x * y + 1)) (by positivity)).mono fun _ h => 𝓢.grids.law.mono fun _ => And.intro h)]
    with j area y n o ⟨small, law⟩
  have l := h.le (R.i j); have := N.lat_le_ball (R.i j)
  have v := withinEach (N := N) (s := s) (t := t) (Θ := m) (of_mono h.le) le_rfl j
  let g (z) := len (Y (R.i j)) (twist m (N.lat (R.i j)) ⊔ sub (N.ker (R.i j) z))
  have b : Bdd g := WithinEach.bdd ⟨m, fun _ => le_sup_of_le_left ((twist m).mono l)⟩
  refine ⟨v, (𝓢.grids.mean.mono (g := fun ω => ∑ r ∈ s j, ∑ c ∈ t j, (R.C j).μ * g ((R.C j).pt ω r c)) (fun ω => ?_) v.bdd).trans ?_⟩
  · refine (len_finsetInf_le _ _ _ fun _ _ => within_finsetInf_iff.2 (by within)).trans (sum_le_sum fun r _ => ?_)
    refine (len_finsetInf_le _ _ _ (by within)).trans (sum_le_sum fun c _ => ?_)
    have := len_sup_jets (Z := twist m (N.lat (R.i j)) ⊔ sub (N.ker (R.i j) ((R.C j).pt ω r c))) (((R.C j).cone ω).on_ker r c) y (by sites) (by within)
    rw [Cone.exc_ker] at this
    exact (len_mono_right _ (by grw [N.lat_le_ball]; simp [sup_assoc, sup_comm]) (by within)).trans this.le
  have small : 𝓢.w g ≤ _ := (N.lenShare_ker l.within ..).trans_le small
  have := (R.C j).pos; have := (R.C j).ρ.pos; have := (R.C j).γ.pos; have := e.rank_pos (R.i j)
  simp only [Weight.map_sum, Weight.const_mul, law _ _ g b, sum_const, nsmul_eq_mul]
  rw [← le_div_iff₀' (by positivity)] at area
  grw [← mul_assoc, small, area]
  apply le_of_eq; field_simp; simp

theorem Even.of_times (e : 𝓢.Even (N.times E).familySample) (p : ∀ i, 0 < rk (E i)) (o : N.IsSupportedOn S) (v : ∀ i, On (S i)ᶜ (E i)) : 𝓢.Even N.familySample where
  rank_eq i z := mul_left_cancel₀ (p i).ne' <| by
    rw [← rank_times p o v, ← e.excess_kernel_eq_weight_rank i z, Fam.rank_familySample, mul_comm]
    simpa using (excess_inf_sup_of_on_compl₂ (o.source i) (o.kernel i z) (v i) (Class.bot _)).symm
  rank_pos i := pos_of_mul_pos_right (rank_times p o v i ▸ e.rank_pos i) (p i).le

theorem Spans.rank (s : 𝓢.Spans 𝒰 V Sᶜ E n) (e : 𝓢.Even N.familySample) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) :
    0 < n ∧ ∀ᶠ i in 𝒰, rk (E i) * 𝓢.w (N.familySample i).rank = n * 𝓢.w ((N * V).familySample i).rank :=
  ⟨s.rk_eq.exists.elim fun i h => pos_of_mul_pos_left (h ▸ s.pos i) (𝓢.w.nonneg (by simp) (Bdd.rank (fun _ => _) id)),
    s.rk_eq.mono fun i h => by rw [h, o.familySample_mul v, Pi.mul_apply, e.mean_rank_mul]; ring⟩

theorem Pencil.negative (h : 𝓢.Pencil 𝒰 N V E d) (r : 𝓢.Rect 𝒰 (N.times E).familySample a b) (r' : 𝓢.Rect 𝒰 (N * V).familySample a' b) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ)
    (s : 𝓢.Spans 𝒰 V Sᶜ E n) (l : d < d') : 𝓢.grids.Negative 𝒰 (N.times E) (N * V) a a' b d' where
  source := r.plain
  target := r'.plain
  lat_le i := lat_mono (inf_le_inf_left _ (s.le i))
  ker_le i _ := inf_le_inf (inf_le_inf_left _ (s.le i)) le_sup_left
  rank := ⟨n, by simpa only [rank_times s.pos o s.on] using s.rank (r.of_times s.pos o s.on) o v⟩
  near {R} c t τ p m := by
    have e (t) : ∀ᶠ j in R.l, ∀ ω, (R.of (N.times E).lat ⊓ R.van (N.times E) t (one c) τ) j ω = (R.of (N.times E).lat ⊓ R.van N t (one c) τ) j ω :=
      (R.eventually (.of_forall (𝓢.grids.van_times o s.on))).mono fun j h ω => by
        have : (N.times E).lat (R.i j) ≤ sub (E (R.i j)) := lat_le_sub_iff.2 inf_le_right
        simp only [Pi.inf_apply, Run.of]; rw [← inf_of_le_left this, inf_assoc, (h ..).2, inf_assoc]
    have : R.of (N.times E).lat ⊓ R.van (N * V) ⊤ (one c) τ ⊓ R.van N t (one c) τ ≼[R.col (N.times E)] R.van N ⊤ (one c) τ := fun ε e => by
      filter_upwards [R.swap.eventually (h τ p ε e), m (τ + d) (by simpa)] with j h m
      refine ⟨withinEach (inf_le_of_left_le inf_le_left) le_rfl j, ?_⟩
      simpa only [zero_add, Grid.van_swap] using! (Grid.mean_len_le_iff ..).1 (h (c j) _ m)
    refine Near.mono' this.lenLe.inf_self (((e t).and (e ⊤)).mono fun j h ω => ⟨inf_le_inf_left _ ?_ |> (inf_idem _).ge.trans |>.trans (inf_le_inf_right _ inf_le_left), ?_⟩)
    · exact ((inf_le_inf_right _ inf_le_left).trans (h.1 ω).le).trans inf_le_right
    · exact ((inf_le_inf_right _ (inf_le_of_left_le inf_le_left)).trans (h.2 ω).ge).trans inf_le_right

instance : Diagonal 𝓢 𝒰 where
  order {N V S E a b A n w k θ Y J J' m} r r' o v s p k₀ θ₀ m₀ mb wide y j j' l V' S' E' n' a' J'' o' y' v' s' r'' j'' m₁ ε e := by
    have ⟨n₀, rank⟩ := s'.rank r.toEven o' v'
    refine Run.eventually_of_forall fun R => ?_
    have h := (p.negative r r' o v s (lt_add_of_pos_right _ θ₀)).divides (R := R) 𝓢.diagonal 𝓢.alike_swap (r.seen y k₀) (r'.seen j (by linarith))
      (j'.near_van r'.toEven) l k₀ θ₀ m₀ mb (by linarith)
    obtain ⟨x, h⟩ := (h.times o' y' s'.on s'.le n₀ rank).lenLe r''.plain (fun i => (inf_le_inf (y.le i) (lat_mono (s'.le i))).trans (lat_inf _ _).ge)
      (r''.seen j'' (by linarith)) (by linarith) m₁
    exact (h ε e).mono fun j h => ⟨x j, (Grid.mean_len_le_iff ..).2 (by simpa only [add_sub_assoc] using! h.2)⟩

end Surface
end RankTwoForms.Component
