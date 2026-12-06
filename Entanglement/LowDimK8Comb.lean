/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Types
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

def B40 : Nat := 1099511627776

structure Vec8 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  deriving DecidableEq
def Vec8.zero : Vec8 := ⟨0,0,0,0,0,0,0,0⟩
def Vec8.add (pow : Pow33) (a : Vec8) (ci w : Nat) : Vec8 :=
  let x := w * pow.get (ci % 33)
  let l := ci / 33
  if l ≤ 3 then
    if l ≤ 1 then
      if l ≤ 0 then
        { a with v0 := a.v0 + x }
      else
        { a with v1 := a.v1 + x }
    else
      if l ≤ 2 then
        { a with v2 := a.v2 + x }
      else
        { a with v3 := a.v3 + x }
  else
    if l ≤ 5 then
      if l ≤ 4 then
        { a with v4 := a.v4 + x }
      else
        { a with v5 := a.v5 + x }
    else
      if l ≤ 6 then
        { a with v6 := a.v6 + x }
      else
        { a with v7 := a.v7 + x }

def unpackToVec8 (pow : Pow33) : Nat → Nat → Vec8 → Vec8
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else
      let e := x % P48
      unpackToVec8 pow fuel (x / P48) (acc.add pow (e % 512) (e / 512))

def fact8 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | 5 => 120
  | 6 => 720
  | 7 => 5040
  | 8 => 40320
  | 9 => 362880
  | _ => 1

def comb8 (n k : Nat) : Nat := if k > n then 0 else fact8 n / (fact8 k * fact8 (n - k))
def falling : Nat → Nat → Nat | _, 0 => 1 | x, m + 1 => x * falling (x - 1) m
def matIdx (x : Nat) : Nat :=
  if x < 4503668368019493 then
    if x < 282574496731143 then
      if x < 281543701631268 then
        if x < 281479543521618 then
          if x < 281479290884193 then
            if x < 281479278104868 then
              if x < 281479276138818 then
                if x < 281479275155793 then
                  0
                else
                  25
              else
                if x < 281479277121843 then
                  58
                else
                  92
            else
              if x < 281479280070918 then
                if x < 281479279087893 then
                  126
                else
                  160
              else
                if x < 281479289901168 then
                  194
                else
                  4
          else
            if x < 281479294816293 then
              if x < 281479292850243 then
                if x < 281479291867218 then
                  29
                else
                  62
              else
                if x < 281479293833268 then
                  96
                else
                  130
            else
              if x < 281479541555568 then
                if x < 281479295799318 then
                  164
                else
                  198
              else
                if x < 281479542538593 then
                  11
                else
                  37
        else
          if x < 281479560233043 then
            if x < 281479547453718 then
              if x < 281479545487668 then
                if x < 281479544504643 then
                  70
                else
                  104
              else
                if x < 281479546470693 then
                  138
                else
                  172
            else
              if x < 281479558266993 then
                if x < 281479557283968 then
                  206
                else
                  18
              else
                if x < 281479559250018 then
                  45
                else
                  78
          else
            if x < 281543697699168 then
              if x < 281479562199093 then
                if x < 281479561216068 then
                  112
                else
                  146
              else
                if x < 281479563182118 then
                  180
                else
                  214
            else
              if x < 281543699665218 then
                if x < 281543698682193 then
                  1
                else
                  26
              else
                if x < 281543700648243 then
                  59
                else
                  93
      else
        if x < 281543969997093 then
          if x < 281543718342693 then
            if x < 281543714410593 then
              if x < 281543703597318 then
                if x < 281543702614293 then
                  127
                else
                  161
              else
                if x < 281543713427568 then
                  195
                else
                  5
            else
              if x < 281543716376643 then
                if x < 281543715393618 then
                  30
                else
                  63
              else
                if x < 281543717359668 then
                  97
                else
                  131
          else
            if x < 281543966064993 then
              if x < 281543720308743 then
                if x < 281543719325718 then
                  165
                else
                  199
              else
                if x < 281543965081968 then
                  228
                else
                  12
            else
              if x < 281543968031043 then
                if x < 281543967048018 then
                  38
                else
                  71
              else
                if x < 281543969014068 then
                  105
                else
                  139
        else
          if x < 281543986708518 then
            if x < 281543982776418 then
              if x < 281543971963143 then
                if x < 281543970980118 then
                  173
                else
                  207
              else
                if x < 281543981793393 then
                  235
                else
                  46
            else
              if x < 281543984742468 then
                if x < 281543983759443 then
                  79
                else
                  113
              else
                if x < 281543985725493 then
                  147
                else
                  181
          else
            if x < 282574491816018 then
              if x < 282574489849968 then
                if x < 281543987691543 then
                  215
                else
                  242
              else
                if x < 282574490832993 then
                  7
                else
                  32
            else
              if x < 282574493782068 then
                if x < 282574492799043 then
                  65
                else
                  99
              else
                if x < 282574494765093 then
                  133
                else
                  if x < 282574495748118 then
                    167
                  else
                    201
    else
      if x < 4503603940560993 then
        if x < 299067171143943 then
          if x < 282574764113943 then
            if x < 282574760181843 then
              if x < 282574758215793 then
                if x < 282574757232768 then
                  230
                else
                  19
              else
                if x < 282574759198818 then
                  48
                else
                  81
            else
              if x < 282574762147893 then
                if x < 282574761164868 then
                  115
                else
                  149
              else
                if x < 282574763130918 then
                  183
                else
                  217
          else
            if x < 299067167211843 then
              if x < 299067165245793 then
                if x < 299067164262768 then
                  244
                else
                  14
              else
                if x < 299067166228818 then
                  40
                else
                  73
            else
              if x < 299067169177893 then
                if x < 299067168194868 then
                  107
                else
                  141
              else
                if x < 299067170160918 then
                  175
                else
                  209
        else
          if x < 299067186872343 then
            if x < 299067182940243 then
              if x < 299067180974193 then
                if x < 299067179991168 then
                  237
                else
                  21
              else
                if x < 299067181957218 then
                  50
                else
                  83
            else
              if x < 299067184906293 then
                if x < 299067183923268 then
                  117
                else
                  151
              else
                if x < 299067185889318 then
                  185
                else
                  219
          else
            if x < 4503603926798643 then
              if x < 4503603924832593 then
                if x < 4503603923849568 then
                  246
                else
                  2
              else
                if x < 4503603925815618 then
                  27
                else
                  60
            else
              if x < 4503603928764693 then
                if x < 4503603927781668 then
                  94
                else
                  128
              else
                if x < 4503603929747718 then
                  162
                else
                  if x < 4503603939577968 then
                    196
                  else
                    6
      else
        if x < 4503604208926818 then
          if x < 4503604192215393 then
            if x < 4503603944493093 then
              if x < 4503603942527043 then
                if x < 4503603941544018 then
                  31
                else
                  64
              else
                if x < 4503603943510068 then
                  98
                else
                  132
            else
              if x < 4503603946459143 then
                if x < 4503603945476118 then
                  166
                else
                  200
              else
                if x < 4503604191232368 then
                  229
                else
                  13
          else
            if x < 4503604196147493 then
              if x < 4503604194181443 then
                if x < 4503604193198418 then
                  39
                else
                  72
              else
                if x < 4503604195164468 then
                  106
                else
                  140
            else
              if x < 4503604198113543 then
                if x < 4503604197130518 then
                  174
                else
                  208
              else
                if x < 4503604207943793 then
                  236
                else
                  47
        else
          if x < 4503668349342018 then
            if x < 4503604212858918 then
              if x < 4503604210892868 then
                if x < 4503604209909843 then
                  80
                else
                  114
              else
                if x < 4503604211875893 then
                  148
                else
                  182
            else
              if x < 4503668347375968 then
                if x < 4503604213841943 then
                  216
                else
                  243
              else
                if x < 4503668348358993 then
                  3
                else
                  28
          else
            if x < 4503668353274118 then
              if x < 4503668351308068 then
                if x < 4503668350325043 then
                  61
                else
                  95
              else
                if x < 4503668352291093 then
                  129
                else
                  163
            else
              if x < 4503668365070418 then
                if x < 4503668364087393 then
                  197
                else
                  34
              else
                if x < 4503668366053443 then
                  67
                else
                  if x < 4503668367036468 then
                    101
                  else
                    135
  else
    if x < 72057662757933168 then
      if x < 4504699414773768 then
        if x < 4503668638351368 then
          if x < 4503668620656918 then
            if x < 4503668616724818 then
              if x < 4503668369985543 then
                if x < 4503668369002518 then
                  169
                else
                  203
              else
                if x < 4503668615741793 then
                  232
                else
                  42
            else
              if x < 4503668618690868 then
                if x < 4503668617707843 then
                  75
                else
                  109
              else
                if x < 4503668619673893 then
                  143
                else
                  177
          else
            if x < 4503668634419268 then
              if x < 4503668632453218 then
                if x < 4503668621639943 then
                  211
                else
                  239
              else
                if x < 4503668633436243 then
                  85
                else
                  119
            else
              if x < 4503668636385318 then
                if x < 4503668635402293 then
                  153
                else
                  187
              else
                if x < 4503668637368343 then
                  221
                else
                  248
        else
          if x < 4504699146407943 then
            if x < 4504699142475843 then
              if x < 4504699140509793 then
                if x < 4504699139526768 then
                  255
                else
                  9
              else
                if x < 4504699141492818 then
                  35
                else
                  68
            else
              if x < 4504699144441893 then
                if x < 4504699143458868 then
                  102
                else
                  136
              else
                if x < 4504699145424918 then
                  170
                else
                  204
          else
            if x < 4504699410841668 then
              if x < 4504699408875618 then
                if x < 4504699407892593 then
                  233
                else
                  52
              else
                if x < 4504699409858643 then
                  86
                else
                  120
            else
              if x < 4504699412807718 then
                if x < 4504699411824693 then
                  154
                else
                  188
              else
                if x < 4504699413790743 then
                  222
                else
                  249
      else
        if x < 4521191837532168 then
          if x < 4521191820820743 then
            if x < 4521191816888643 then
              if x < 4521191814922593 then
                if x < 4521191813939568 then
                  256
                else
                  16
              else
                if x < 4521191815905618 then
                  43
                else
                  76
            else
              if x < 4521191818854693 then
                if x < 4521191817871668 then
                  110
                else
                  144
              else
                if x < 4521191819837718 then
                  178
                else
                  212
          else
            if x < 4521191833600068 then
              if x < 4521191831634018 then
                if x < 4521191830650993 then
                  240
                else
                  54
              else
                if x < 4521191832617043 then
                  88
                else
                  122
            else
              if x < 4521191835566118 then
                if x < 4521191834583093 then
                  156
                else
                  190
              else
                if x < 4521191836549143 then
                  224
                else
                  251
        else
          if x < 72057598341287943 then
            if x < 72057598337355843 then
              if x < 72057598335389793 then
                if x < 72057598334406768 then
                  258
                else
                  8
              else
                if x < 72057598336372818 then
                  33
                else
                  66
            else
              if x < 72057598339321893 then
                if x < 72057598338338868 then
                  100
                else
                  134
              else
                if x < 72057598340304918 then
                  168
                else
                  202
          else
            if x < 72057598604738643 then
              if x < 72057598602772593 then
                if x < 72057598601789568 then
                  231
                else
                  20
              else
                if x < 72057598603755618 then
                  49
                else
                  82
            else
              if x < 72057598606704693 then
                if x < 72057598605721668 then
                  116
                else
                  150
              else
                if x < 72057598607687718 then
                  184
                else
                  if x < 72057598608670743 then
                    218
                  else
                    245
    else
      if x < 1152921508919050368 then
        if x < 72075186224496768 then
          if x < 72057663026298993 then
            if x < 72057662761865268 then
              if x < 72057662759899218 then
                if x < 72057662758916193 then
                  10
                else
                  36
              else
                if x < 72057662760882243 then
                  69
                else
                  103
            else
              if x < 72057662763831318 then
                if x < 72057662762848293 then
                  137
                else
                  171
              else
                if x < 72057662764814343 then
                  205
                else
                  234
          else
            if x < 72057663030231093 then
              if x < 72057663028265043 then
                if x < 72057663027282018 then
                  53
                else
                  87
              else
                if x < 72057663029248068 then
                  121
                else
                  155
            else
              if x < 72057663032197143 then
                if x < 72057663031214118 then
                  189
                else
                  223
              else
                if x < 72057663033180168 then
                  250
                else
                  257
        else
          if x < 72075186232360968 then
            if x < 72075186228428868 then
              if x < 72075186226462818 then
                if x < 72075186225479793 then
                  23
                else
                  56
              else
                if x < 72075186227445843 then
                  90
                else
                  124
            else
              if x < 72075186230394918 then
                if x < 72075186229411893 then
                  158
                else
                  192
              else
                if x < 72075186231377943 then
                  226
                else
                  253
          else
            if x < 1152921508906271043 then
              if x < 1152921508904304993 then
                if x < 1152921508903321968 then
                  260
                else
                  15
              else
                if x < 1152921508905288018 then
                  41
                else
                  74
            else
              if x < 1152921508908237093 then
                if x < 1152921508907254068 then
                  108
                else
                  142
              else
                if x < 1152921508909220118 then
                  176
                else
                  if x < 1152921508910203143 then
                    210
                  else
                    238
      else
        if x < 1152921573343559793 then
          if x < 1152921573326848368 then
            if x < 1152921508922982468 then
              if x < 1152921508921016418 then
                if x < 1152921508920033393 then
                  22
                else
                  51
              else
                if x < 1152921508921999443 then
                  84
                else
                  118
            else
              if x < 1152921508924948518 then
                if x < 1152921508923965493 then
                  152
                else
                  186
              else
                if x < 1152921508925931543 then
                  220
                else
                  247
          else
            if x < 1152921573330780468 then
              if x < 1152921573328814418 then
                if x < 1152921573327831393 then
                  17
                else
                  44
              else
                if x < 1152921573329797443 then
                  77
                else
                  111
            else
              if x < 1152921573332746518 then
                if x < 1152921573331763493 then
                  145
                else
                  179
              else
                if x < 1152921573333729543 then
                  213
                else
                  241
        else
          if x < 1152922604118999168 then
            if x < 1152921573347491893 then
              if x < 1152921573345525843 then
                if x < 1152921573344542818 then
                  55
                else
                  89
              else
                if x < 1152921573346508868 then
                  123
                else
                  157
            else
              if x < 1152921573349457943 then
                if x < 1152921573348474918 then
                  191
                else
                  225
              else
                if x < 1152921573350440968 then
                  252
                else
                  259
          else
            if x < 1152922604122931268 then
              if x < 1152922604120965218 then
                if x < 1152922604119982193 then
                  24
                else
                  57
              else
                if x < 1152922604121948243 then
                  91
                else
                  125
            else
              if x < 1152922604124897318 then
                if x < 1152922604123914293 then
                  159
                else
                  193
              else
                if x < 1152922604125880343 then
                  227
                else
                  if x < 1152922604126863368 then
                    254
                  else
                    261

structure Mat4 where
  m00 : Nat
  m01 : Nat
  m02 : Nat
  m03 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m20 : Nat
  m21 : Nat
  m22 : Nat
  m23 : Nat
  m30 : Nat
  m31 : Nat
  m32 : Nat
  m33 : Nat


def Vec8.addMat (pow : Pow33) (a : Vec8) (pm w : Nat) : Vec8 :=
  if pm < 4503668368019493 then
    if pm < 282574496731143 then
      if pm < 281543701631268 then
        if pm < 281479543521618 then
          if pm < 281479290884193 then
            if pm < 281479278104868 then
              if pm < 281479276138818 then
                if pm < 281479275155793 then
                  { a with v0 := a.v0 + w * pow.p0 }
                else
                  { a with v0 := a.v0 + w * pow.p25 }
              else
                if pm < 281479277121843 then
                  { a with v1 := a.v1 + w * pow.p25 }
                else
                  { a with v2 := a.v2 + w * pow.p26 }
            else
              if pm < 281479280070918 then
                if pm < 281479279087893 then
                  { a with v3 := a.v3 + w * pow.p27 }
                else
                  { a with v4 := a.v4 + w * pow.p28 }
              else
                if pm < 281479289901168 then
                  { a with v5 := a.v5 + w * pow.p29 }
                else
                  { a with v0 := a.v0 + w * pow.p4 }
          else
            if pm < 281479294816293 then
              if pm < 281479292850243 then
                if pm < 281479291867218 then
                  { a with v0 := a.v0 + w * pow.p29 }
                else
                  { a with v1 := a.v1 + w * pow.p29 }
              else
                if pm < 281479293833268 then
                  { a with v2 := a.v2 + w * pow.p30 }
                else
                  { a with v3 := a.v3 + w * pow.p31 }
            else
              if pm < 281479541555568 then
                if pm < 281479295799318 then
                  { a with v4 := a.v4 + w * pow.p32 }
                else
                  { a with v6 := a.v6 + w * pow.p0 }
              else
                if pm < 281479542538593 then
                  { a with v0 := a.v0 + w * pow.p11 }
                else
                  { a with v1 := a.v1 + w * pow.p4 }
        else
          if pm < 281479560233043 then
            if pm < 281479547453718 then
              if pm < 281479545487668 then
                if pm < 281479544504643 then
                  { a with v2 := a.v2 + w * pow.p4 }
                else
                  { a with v3 := a.v3 + w * pow.p5 }
              else
                if pm < 281479546470693 then
                  { a with v4 := a.v4 + w * pow.p6 }
                else
                  { a with v5 := a.v5 + w * pow.p7 }
            else
              if pm < 281479558266993 then
                if pm < 281479557283968 then
                  { a with v6 := a.v6 + w * pow.p8 }
                else
                  { a with v0 := a.v0 + w * pow.p18 }
              else
                if pm < 281479559250018 then
                  { a with v1 := a.v1 + w * pow.p12 }
                else
                  { a with v2 := a.v2 + w * pow.p12 }
          else
            if pm < 281543697699168 then
              if pm < 281479562199093 then
                if pm < 281479561216068 then
                  { a with v3 := a.v3 + w * pow.p13 }
                else
                  { a with v4 := a.v4 + w * pow.p14 }
              else
                if pm < 281479563182118 then
                  { a with v5 := a.v5 + w * pow.p15 }
                else
                  { a with v6 := a.v6 + w * pow.p16 }
            else
              if pm < 281543699665218 then
                if pm < 281543698682193 then
                  { a with v0 := a.v0 + w * pow.p1 }
                else
                  { a with v0 := a.v0 + w * pow.p26 }
              else
                if pm < 281543700648243 then
                  { a with v1 := a.v1 + w * pow.p26 }
                else
                  { a with v2 := a.v2 + w * pow.p27 }
      else
        if pm < 281543969997093 then
          if pm < 281543718342693 then
            if pm < 281543714410593 then
              if pm < 281543703597318 then
                if pm < 281543702614293 then
                  { a with v3 := a.v3 + w * pow.p28 }
                else
                  { a with v4 := a.v4 + w * pow.p29 }
              else
                if pm < 281543713427568 then
                  { a with v5 := a.v5 + w * pow.p30 }
                else
                  { a with v0 := a.v0 + w * pow.p5 }
            else
              if pm < 281543716376643 then
                if pm < 281543715393618 then
                  { a with v0 := a.v0 + w * pow.p30 }
                else
                  { a with v1 := a.v1 + w * pow.p30 }
              else
                if pm < 281543717359668 then
                  { a with v2 := a.v2 + w * pow.p31 }
                else
                  { a with v3 := a.v3 + w * pow.p32 }
          else
            if pm < 281543966064993 then
              if pm < 281543720308743 then
                if pm < 281543719325718 then
                  { a with v5 := a.v5 + w * pow.p0 }
                else
                  { a with v6 := a.v6 + w * pow.p1 }
              else
                if pm < 281543965081968 then
                  { a with v6 := a.v6 + w * pow.p30 }
                else
                  { a with v0 := a.v0 + w * pow.p12 }
            else
              if pm < 281543968031043 then
                if pm < 281543967048018 then
                  { a with v1 := a.v1 + w * pow.p5 }
                else
                  { a with v2 := a.v2 + w * pow.p5 }
              else
                if pm < 281543969014068 then
                  { a with v3 := a.v3 + w * pow.p6 }
                else
                  { a with v4 := a.v4 + w * pow.p7 }
        else
          if pm < 281543986708518 then
            if pm < 281543982776418 then
              if pm < 281543971963143 then
                if pm < 281543970980118 then
                  { a with v5 := a.v5 + w * pow.p8 }
                else
                  { a with v6 := a.v6 + w * pow.p9 }
              else
                if pm < 281543981793393 then
                  { a with v7 := a.v7 + w * pow.p4 }
                else
                  { a with v1 := a.v1 + w * pow.p13 }
            else
              if pm < 281543984742468 then
                if pm < 281543983759443 then
                  { a with v2 := a.v2 + w * pow.p13 }
                else
                  { a with v3 := a.v3 + w * pow.p14 }
              else
                if pm < 281543985725493 then
                  { a with v4 := a.v4 + w * pow.p15 }
                else
                  { a with v5 := a.v5 + w * pow.p16 }
          else
            if pm < 282574491816018 then
              if pm < 282574489849968 then
                if pm < 281543987691543 then
                  { a with v6 := a.v6 + w * pow.p17 }
                else
                  { a with v7 := a.v7 + w * pow.p11 }
              else
                if pm < 282574490832993 then
                  { a with v0 := a.v0 + w * pow.p7 }
                else
                  { a with v0 := a.v0 + w * pow.p32 }
            else
              if pm < 282574493782068 then
                if pm < 282574492799043 then
                  { a with v1 := a.v1 + w * pow.p32 }
                else
                  { a with v3 := a.v3 + w * pow.p0 }
              else
                if pm < 282574494765093 then
                  { a with v4 := a.v4 + w * pow.p1 }
                else
                  if pm < 282574495748118 then
                    { a with v5 := a.v5 + w * pow.p2 }
                  else
                    { a with v6 := a.v6 + w * pow.p3 }
    else
      if pm < 4503603940560993 then
        if pm < 299067171143943 then
          if pm < 282574764113943 then
            if pm < 282574760181843 then
              if pm < 282574758215793 then
                if pm < 282574757232768 then
                  { a with v6 := a.v6 + w * pow.p32 }
                else
                  { a with v0 := a.v0 + w * pow.p19 }
              else
                if pm < 282574759198818 then
                  { a with v1 := a.v1 + w * pow.p15 }
                else
                  { a with v2 := a.v2 + w * pow.p15 }
            else
              if pm < 282574762147893 then
                if pm < 282574761164868 then
                  { a with v3 := a.v3 + w * pow.p16 }
                else
                  { a with v4 := a.v4 + w * pow.p17 }
              else
                if pm < 282574763130918 then
                  { a with v5 := a.v5 + w * pow.p18 }
                else
                  { a with v6 := a.v6 + w * pow.p19 }
          else
            if pm < 299067167211843 then
              if pm < 299067165245793 then
                if pm < 299067164262768 then
                  { a with v7 := a.v7 + w * pow.p13 }
                else
                  { a with v0 := a.v0 + w * pow.p14 }
              else
                if pm < 299067166228818 then
                  { a with v1 := a.v1 + w * pow.p7 }
                else
                  { a with v2 := a.v2 + w * pow.p7 }
            else
              if pm < 299067169177893 then
                if pm < 299067168194868 then
                  { a with v3 := a.v3 + w * pow.p8 }
                else
                  { a with v4 := a.v4 + w * pow.p9 }
              else
                if pm < 299067170160918 then
                  { a with v5 := a.v5 + w * pow.p10 }
                else
                  { a with v6 := a.v6 + w * pow.p11 }
        else
          if pm < 299067186872343 then
            if pm < 299067182940243 then
              if pm < 299067180974193 then
                if pm < 299067179991168 then
                  { a with v7 := a.v7 + w * pow.p6 }
                else
                  { a with v0 := a.v0 + w * pow.p21 }
              else
                if pm < 299067181957218 then
                  { a with v1 := a.v1 + w * pow.p17 }
                else
                  { a with v2 := a.v2 + w * pow.p17 }
            else
              if pm < 299067184906293 then
                if pm < 299067183923268 then
                  { a with v3 := a.v3 + w * pow.p18 }
                else
                  { a with v4 := a.v4 + w * pow.p19 }
              else
                if pm < 299067185889318 then
                  { a with v5 := a.v5 + w * pow.p20 }
                else
                  { a with v6 := a.v6 + w * pow.p21 }
          else
            if pm < 4503603926798643 then
              if pm < 4503603924832593 then
                if pm < 4503603923849568 then
                  { a with v7 := a.v7 + w * pow.p15 }
                else
                  { a with v0 := a.v0 + w * pow.p2 }
              else
                if pm < 4503603925815618 then
                  { a with v0 := a.v0 + w * pow.p27 }
                else
                  { a with v1 := a.v1 + w * pow.p27 }
            else
              if pm < 4503603928764693 then
                if pm < 4503603927781668 then
                  { a with v2 := a.v2 + w * pow.p28 }
                else
                  { a with v3 := a.v3 + w * pow.p29 }
              else
                if pm < 4503603929747718 then
                  { a with v4 := a.v4 + w * pow.p30 }
                else
                  if pm < 4503603939577968 then
                    { a with v5 := a.v5 + w * pow.p31 }
                  else
                    { a with v0 := a.v0 + w * pow.p6 }
      else
        if pm < 4503604208926818 then
          if pm < 4503604192215393 then
            if pm < 4503603944493093 then
              if pm < 4503603942527043 then
                if pm < 4503603941544018 then
                  { a with v0 := a.v0 + w * pow.p31 }
                else
                  { a with v1 := a.v1 + w * pow.p31 }
              else
                if pm < 4503603943510068 then
                  { a with v2 := a.v2 + w * pow.p32 }
                else
                  { a with v4 := a.v4 + w * pow.p0 }
            else
              if pm < 4503603946459143 then
                if pm < 4503603945476118 then
                  { a with v5 := a.v5 + w * pow.p1 }
                else
                  { a with v6 := a.v6 + w * pow.p2 }
              else
                if pm < 4503604191232368 then
                  { a with v6 := a.v6 + w * pow.p31 }
                else
                  { a with v0 := a.v0 + w * pow.p13 }
          else
            if pm < 4503604196147493 then
              if pm < 4503604194181443 then
                if pm < 4503604193198418 then
                  { a with v1 := a.v1 + w * pow.p6 }
                else
                  { a with v2 := a.v2 + w * pow.p6 }
              else
                if pm < 4503604195164468 then
                  { a with v3 := a.v3 + w * pow.p7 }
                else
                  { a with v4 := a.v4 + w * pow.p8 }
            else
              if pm < 4503604198113543 then
                if pm < 4503604197130518 then
                  { a with v5 := a.v5 + w * pow.p9 }
                else
                  { a with v6 := a.v6 + w * pow.p10 }
              else
                if pm < 4503604207943793 then
                  { a with v7 := a.v7 + w * pow.p5 }
                else
                  { a with v1 := a.v1 + w * pow.p14 }
        else
          if pm < 4503668349342018 then
            if pm < 4503604212858918 then
              if pm < 4503604210892868 then
                if pm < 4503604209909843 then
                  { a with v2 := a.v2 + w * pow.p14 }
                else
                  { a with v3 := a.v3 + w * pow.p15 }
              else
                if pm < 4503604211875893 then
                  { a with v4 := a.v4 + w * pow.p16 }
                else
                  { a with v5 := a.v5 + w * pow.p17 }
            else
              if pm < 4503668347375968 then
                if pm < 4503604213841943 then
                  { a with v6 := a.v6 + w * pow.p18 }
                else
                  { a with v7 := a.v7 + w * pow.p12 }
              else
                if pm < 4503668348358993 then
                  { a with v0 := a.v0 + w * pow.p3 }
                else
                  { a with v0 := a.v0 + w * pow.p28 }
          else
            if pm < 4503668353274118 then
              if pm < 4503668351308068 then
                if pm < 4503668350325043 then
                  { a with v1 := a.v1 + w * pow.p28 }
                else
                  { a with v2 := a.v2 + w * pow.p29 }
              else
                if pm < 4503668352291093 then
                  { a with v3 := a.v3 + w * pow.p30 }
                else
                  { a with v4 := a.v4 + w * pow.p31 }
            else
              if pm < 4503668365070418 then
                if pm < 4503668364087393 then
                  { a with v5 := a.v5 + w * pow.p32 }
                else
                  { a with v1 := a.v1 + w * pow.p1 }
              else
                if pm < 4503668366053443 then
                  { a with v2 := a.v2 + w * pow.p1 }
                else
                  if pm < 4503668367036468 then
                    { a with v3 := a.v3 + w * pow.p2 }
                  else
                    { a with v4 := a.v4 + w * pow.p3 }
  else
    if pm < 72057662757933168 then
      if pm < 4504699414773768 then
        if pm < 4503668638351368 then
          if pm < 4503668620656918 then
            if pm < 4503668616724818 then
              if pm < 4503668369985543 then
                if pm < 4503668369002518 then
                  { a with v5 := a.v5 + w * pow.p4 }
                else
                  { a with v6 := a.v6 + w * pow.p5 }
              else
                if pm < 4503668615741793 then
                  { a with v7 := a.v7 + w * pow.p1 }
                else
                  { a with v1 := a.v1 + w * pow.p9 }
            else
              if pm < 4503668618690868 then
                if pm < 4503668617707843 then
                  { a with v2 := a.v2 + w * pow.p9 }
                else
                  { a with v3 := a.v3 + w * pow.p10 }
              else
                if pm < 4503668619673893 then
                  { a with v4 := a.v4 + w * pow.p11 }
                else
                  { a with v5 := a.v5 + w * pow.p12 }
          else
            if pm < 4503668634419268 then
              if pm < 4503668632453218 then
                if pm < 4503668621639943 then
                  { a with v6 := a.v6 + w * pow.p13 }
                else
                  { a with v7 := a.v7 + w * pow.p8 }
              else
                if pm < 4503668633436243 then
                  { a with v2 := a.v2 + w * pow.p19 }
                else
                  { a with v3 := a.v3 + w * pow.p20 }
            else
              if pm < 4503668636385318 then
                if pm < 4503668635402293 then
                  { a with v4 := a.v4 + w * pow.p21 }
                else
                  { a with v5 := a.v5 + w * pow.p22 }
              else
                if pm < 4503668637368343 then
                  { a with v6 := a.v6 + w * pow.p23 }
                else
                  { a with v7 := a.v7 + w * pow.p17 }
        else
          if pm < 4504699146407943 then
            if pm < 4504699142475843 then
              if pm < 4504699140509793 then
                if pm < 4504699139526768 then
                  { a with v7 := a.v7 + w * pow.p24 }
                else
                  { a with v0 := a.v0 + w * pow.p9 }
              else
                if pm < 4504699141492818 then
                  { a with v1 := a.v1 + w * pow.p2 }
                else
                  { a with v2 := a.v2 + w * pow.p2 }
            else
              if pm < 4504699144441893 then
                if pm < 4504699143458868 then
                  { a with v3 := a.v3 + w * pow.p3 }
                else
                  { a with v4 := a.v4 + w * pow.p4 }
              else
                if pm < 4504699145424918 then
                  { a with v5 := a.v5 + w * pow.p5 }
                else
                  { a with v6 := a.v6 + w * pow.p6 }
          else
            if pm < 4504699410841668 then
              if pm < 4504699408875618 then
                if pm < 4504699407892593 then
                  { a with v7 := a.v7 + w * pow.p2 }
                else
                  { a with v1 := a.v1 + w * pow.p19 }
              else
                if pm < 4504699409858643 then
                  { a with v2 := a.v2 + w * pow.p20 }
                else
                  { a with v3 := a.v3 + w * pow.p21 }
            else
              if pm < 4504699412807718 then
                if pm < 4504699411824693 then
                  { a with v4 := a.v4 + w * pow.p22 }
                else
                  { a with v5 := a.v5 + w * pow.p23 }
              else
                if pm < 4504699413790743 then
                  { a with v6 := a.v6 + w * pow.p24 }
                else
                  { a with v7 := a.v7 + w * pow.p18 }
      else
        if pm < 4521191837532168 then
          if pm < 4521191820820743 then
            if pm < 4521191816888643 then
              if pm < 4521191814922593 then
                if pm < 4521191813939568 then
                  { a with v7 := a.v7 + w * pow.p25 }
                else
                  { a with v0 := a.v0 + w * pow.p16 }
              else
                if pm < 4521191815905618 then
                  { a with v1 := a.v1 + w * pow.p10 }
                else
                  { a with v2 := a.v2 + w * pow.p10 }
            else
              if pm < 4521191818854693 then
                if pm < 4521191817871668 then
                  { a with v3 := a.v3 + w * pow.p11 }
                else
                  { a with v4 := a.v4 + w * pow.p12 }
              else
                if pm < 4521191819837718 then
                  { a with v5 := a.v5 + w * pow.p13 }
                else
                  { a with v6 := a.v6 + w * pow.p14 }
          else
            if pm < 4521191833600068 then
              if pm < 4521191831634018 then
                if pm < 4521191830650993 then
                  { a with v7 := a.v7 + w * pow.p9 }
                else
                  { a with v1 := a.v1 + w * pow.p21 }
              else
                if pm < 4521191832617043 then
                  { a with v2 := a.v2 + w * pow.p22 }
                else
                  { a with v3 := a.v3 + w * pow.p23 }
            else
              if pm < 4521191835566118 then
                if pm < 4521191834583093 then
                  { a with v4 := a.v4 + w * pow.p24 }
                else
                  { a with v5 := a.v5 + w * pow.p25 }
              else
                if pm < 4521191836549143 then
                  { a with v6 := a.v6 + w * pow.p26 }
                else
                  { a with v7 := a.v7 + w * pow.p20 }
        else
          if pm < 72057598341287943 then
            if pm < 72057598337355843 then
              if pm < 72057598335389793 then
                if pm < 72057598334406768 then
                  { a with v7 := a.v7 + w * pow.p27 }
                else
                  { a with v0 := a.v0 + w * pow.p8 }
              else
                if pm < 72057598336372818 then
                  { a with v1 := a.v1 + w * pow.p0 }
                else
                  { a with v2 := a.v2 + w * pow.p0 }
            else
              if pm < 72057598339321893 then
                if pm < 72057598338338868 then
                  { a with v3 := a.v3 + w * pow.p1 }
                else
                  { a with v4 := a.v4 + w * pow.p2 }
              else
                if pm < 72057598340304918 then
                  { a with v5 := a.v5 + w * pow.p3 }
                else
                  { a with v6 := a.v6 + w * pow.p4 }
          else
            if pm < 72057598604738643 then
              if pm < 72057598602772593 then
                if pm < 72057598601789568 then
                  { a with v7 := a.v7 + w * pow.p0 }
                else
                  { a with v0 := a.v0 + w * pow.p20 }
              else
                if pm < 72057598603755618 then
                  { a with v1 := a.v1 + w * pow.p16 }
                else
                  { a with v2 := a.v2 + w * pow.p16 }
            else
              if pm < 72057598606704693 then
                if pm < 72057598605721668 then
                  { a with v3 := a.v3 + w * pow.p17 }
                else
                  { a with v4 := a.v4 + w * pow.p18 }
              else
                if pm < 72057598607687718 then
                  { a with v5 := a.v5 + w * pow.p19 }
                else
                  if pm < 72057598608670743 then
                    { a with v6 := a.v6 + w * pow.p20 }
                  else
                    { a with v7 := a.v7 + w * pow.p14 }
    else
      if pm < 1152921508919050368 then
        if pm < 72075186224496768 then
          if pm < 72057663026298993 then
            if pm < 72057662761865268 then
              if pm < 72057662759899218 then
                if pm < 72057662758916193 then
                  { a with v0 := a.v0 + w * pow.p10 }
                else
                  { a with v1 := a.v1 + w * pow.p3 }
              else
                if pm < 72057662760882243 then
                  { a with v2 := a.v2 + w * pow.p3 }
                else
                  { a with v3 := a.v3 + w * pow.p4 }
            else
              if pm < 72057662763831318 then
                if pm < 72057662762848293 then
                  { a with v4 := a.v4 + w * pow.p5 }
                else
                  { a with v5 := a.v5 + w * pow.p6 }
              else
                if pm < 72057662764814343 then
                  { a with v6 := a.v6 + w * pow.p7 }
                else
                  { a with v7 := a.v7 + w * pow.p3 }
          else
            if pm < 72057663030231093 then
              if pm < 72057663028265043 then
                if pm < 72057663027282018 then
                  { a with v1 := a.v1 + w * pow.p20 }
                else
                  { a with v2 := a.v2 + w * pow.p21 }
              else
                if pm < 72057663029248068 then
                  { a with v3 := a.v3 + w * pow.p22 }
                else
                  { a with v4 := a.v4 + w * pow.p23 }
            else
              if pm < 72057663032197143 then
                if pm < 72057663031214118 then
                  { a with v5 := a.v5 + w * pow.p24 }
                else
                  { a with v6 := a.v6 + w * pow.p25 }
              else
                if pm < 72057663033180168 then
                  { a with v7 := a.v7 + w * pow.p19 }
                else
                  { a with v7 := a.v7 + w * pow.p26 }
        else
          if pm < 72075186232360968 then
            if pm < 72075186228428868 then
              if pm < 72075186226462818 then
                if pm < 72075186225479793 then
                  { a with v0 := a.v0 + w * pow.p23 }
                else
                  { a with v1 := a.v1 + w * pow.p23 }
              else
                if pm < 72075186227445843 then
                  { a with v2 := a.v2 + w * pow.p24 }
                else
                  { a with v3 := a.v3 + w * pow.p25 }
            else
              if pm < 72075186230394918 then
                if pm < 72075186229411893 then
                  { a with v4 := a.v4 + w * pow.p26 }
                else
                  { a with v5 := a.v5 + w * pow.p27 }
              else
                if pm < 72075186231377943 then
                  { a with v6 := a.v6 + w * pow.p28 }
                else
                  { a with v7 := a.v7 + w * pow.p22 }
          else
            if pm < 1152921508906271043 then
              if pm < 1152921508904304993 then
                if pm < 1152921508903321968 then
                  { a with v7 := a.v7 + w * pow.p29 }
                else
                  { a with v0 := a.v0 + w * pow.p15 }
              else
                if pm < 1152921508905288018 then
                  { a with v1 := a.v1 + w * pow.p8 }
                else
                  { a with v2 := a.v2 + w * pow.p8 }
            else
              if pm < 1152921508908237093 then
                if pm < 1152921508907254068 then
                  { a with v3 := a.v3 + w * pow.p9 }
                else
                  { a with v4 := a.v4 + w * pow.p10 }
              else
                if pm < 1152921508909220118 then
                  { a with v5 := a.v5 + w * pow.p11 }
                else
                  if pm < 1152921508910203143 then
                    { a with v6 := a.v6 + w * pow.p12 }
                  else
                    { a with v7 := a.v7 + w * pow.p7 }
      else
        if pm < 1152921573343559793 then
          if pm < 1152921573326848368 then
            if pm < 1152921508922982468 then
              if pm < 1152921508921016418 then
                if pm < 1152921508920033393 then
                  { a with v0 := a.v0 + w * pow.p22 }
                else
                  { a with v1 := a.v1 + w * pow.p18 }
              else
                if pm < 1152921508921999443 then
                  { a with v2 := a.v2 + w * pow.p18 }
                else
                  { a with v3 := a.v3 + w * pow.p19 }
            else
              if pm < 1152921508924948518 then
                if pm < 1152921508923965493 then
                  { a with v4 := a.v4 + w * pow.p20 }
                else
                  { a with v5 := a.v5 + w * pow.p21 }
              else
                if pm < 1152921508925931543 then
                  { a with v6 := a.v6 + w * pow.p22 }
                else
                  { a with v7 := a.v7 + w * pow.p16 }
          else
            if pm < 1152921573330780468 then
              if pm < 1152921573328814418 then
                if pm < 1152921573327831393 then
                  { a with v0 := a.v0 + w * pow.p17 }
                else
                  { a with v1 := a.v1 + w * pow.p11 }
              else
                if pm < 1152921573329797443 then
                  { a with v2 := a.v2 + w * pow.p11 }
                else
                  { a with v3 := a.v3 + w * pow.p12 }
            else
              if pm < 1152921573332746518 then
                if pm < 1152921573331763493 then
                  { a with v4 := a.v4 + w * pow.p13 }
                else
                  { a with v5 := a.v5 + w * pow.p14 }
              else
                if pm < 1152921573333729543 then
                  { a with v6 := a.v6 + w * pow.p15 }
                else
                  { a with v7 := a.v7 + w * pow.p10 }
        else
          if pm < 1152922604118999168 then
            if pm < 1152921573347491893 then
              if pm < 1152921573345525843 then
                if pm < 1152921573344542818 then
                  { a with v1 := a.v1 + w * pow.p22 }
                else
                  { a with v2 := a.v2 + w * pow.p23 }
              else
                if pm < 1152921573346508868 then
                  { a with v3 := a.v3 + w * pow.p24 }
                else
                  { a with v4 := a.v4 + w * pow.p25 }
            else
              if pm < 1152921573349457943 then
                if pm < 1152921573348474918 then
                  { a with v5 := a.v5 + w * pow.p26 }
                else
                  { a with v6 := a.v6 + w * pow.p27 }
              else
                if pm < 1152921573350440968 then
                  { a with v7 := a.v7 + w * pow.p21 }
                else
                  { a with v7 := a.v7 + w * pow.p28 }
          else
            if pm < 1152922604122931268 then
              if pm < 1152922604120965218 then
                if pm < 1152922604119982193 then
                  { a with v0 := a.v0 + w * pow.p24 }
                else
                  { a with v1 := a.v1 + w * pow.p24 }
              else
                if pm < 1152922604121948243 then
                  { a with v2 := a.v2 + w * pow.p25 }
                else
                  { a with v3 := a.v3 + w * pow.p26 }
            else
              if pm < 1152922604124897318 then
                if pm < 1152922604123914293 then
                  { a with v4 := a.v4 + w * pow.p27 }
                else
                  { a with v5 := a.v5 + w * pow.p28 }
              else
                if pm < 1152922604125880343 then
                  { a with v6 := a.v6 + w * pow.p29 }
                else
                  if pm < 1152922604126863368 then
                    { a with v7 := a.v7 + w * pow.p23 }
                  else
                    { a with v7 := a.v7 + w * pow.p30 }

def sh00 : Nat := 1
def sh10 : Nat := 16
def sh20 : Nat := 256
def sh30 : Nat := 4096
def sh01 : Nat := 65536
def sh11 : Nat := 1048576
def sh21 : Nat := 16777216
def sh31 : Nat := 268435456
def sh02 : Nat := 4294967296
def sh12 : Nat := 68719476736
def sh22 : Nat := 1099511627776
def sh32 : Nat := 17592186044416
def sh03 : Nat := 281474976710656
def sh13 : Nat := 4503599627370496
def sh23 : Nat := 72057594037927936
def sh33 : Nat := 1152921504606846976

def pow16Fast : Nat → Nat
  | 0 => sh00 | 1 => sh10 | 2 => sh20 | 3 => sh30
  | 4 => sh01 | 5 => sh11 | 6 => sh21 | 7 => sh31
  | 8 => sh02 | 9 => sh12 | 10 => sh22 | 11 => sh32
  | 12 => sh03 | 13 => sh13 | 14 => sh23 | _ => sh33

-- Direct accumulator for M1 (ZERO List allocation!)
def acc2x2 (pow : Pow33) (wOuter pmBase rr0 rr1 cc0 cc1 : Nat) : Nat → Nat → Vec8 → Vec8
  | 0, _, acc => acc
  | fuel + 1, m00, acc =>
    let m01 := rr0 - m00
    let m10 := cc0 - m00
    let m11 := rr1 - m10
    let den := fact8 m00 * fact8 m01 * fact8 m10 * fact8 m11
    let pm := pmBase + m00 * sh00 + m01 * sh01 + m10 * sh10 + m11 * sh11
    acc2x2 pow wOuter pmBase rr0 rr1 cc0 cc1 fuel (m00 + 1) (acc.addMat pow pm (wOuter / den))

def accM1Finish (pow : Pow33) (wOuter pm rr0 rr1 cc0 cc1 : Nat) (acc : Vec8) : Vec8 :=
  let lo := if rr0 > cc1 then rr0 - cc1 else 0
  let hi := Nat.min rr0 cc0
  if lo > hi then acc else acc2x2 pow wOuter pm rr0 rr1 cc0 cc1 (hi - lo + 1) lo acc

def accM1C3 (pow : Pow33) (wOuter pm rr0 rr1 cc0 cc1 c3 : Nat) (acc : Vec8) : Vec8 :=
  if c3 == 0 then accM1Finish pow wOuter pm rr0 rr1 cc0 cc1 acc
  else
    let acc := if rr0 > 0 then accM1Finish pow wOuter (pm + sh03) (rr0 - 1) rr1 cc0 cc1 acc else acc
    if rr1 > 0 then accM1Finish pow wOuter (pm + sh13) rr0 (rr1 - 1) cc0 cc1 acc else acc

def accM1C2 (pow : Pow33) (wOuter pm rr0 rr1 cc0 cc1 c2 c3 : Nat) (acc : Vec8) : Vec8 :=
  if c2 == 0 then accM1C3 pow wOuter pm rr0 rr1 cc0 cc1 c3 acc
  else
    let acc := if rr0 > 0 then accM1C3 pow wOuter (pm + sh02) (rr0 - 1) rr1 cc0 cc1 c3 acc else acc
    if rr1 > 0 then accM1C3 pow wOuter (pm + sh12) rr0 (rr1 - 1) cc0 cc1 c3 acc else acc

def accM1R3 (pow : Pow33) (wOuter pm r0 r1 r3 c0 c1 c2 c3 : Nat) (acc : Vec8) : Vec8 :=
  if r3 == 0 then accM1C2 pow wOuter pm r0 r1 c0 c1 c2 c3 acc
  else
    let acc := if c0 > 0 then accM1C2 pow wOuter (pm + sh30) r0 r1 (c0 - 1) c1 c2 c3 acc else acc
    let acc := if c1 > 0 then accM1C2 pow wOuter (pm + sh31) r0 r1 c0 (c1 - 1) c2 c3 acc else acc
    let acc := if c2 > 0 then accM1C2 pow wOuter (pm + sh32) r0 r1 c0 c1 (c2 - 1) c3 acc else acc
    if c3 > 0 then accM1C2 pow wOuter (pm + sh33) r0 r1 c0 c1 c2 (c3 - 1) acc else acc

def accM1 (pow : Pow33) (wOuter pm r0 r1 r2 r3 c0 c1 c2 c3 : Nat) (acc : Vec8) : Vec8 :=
  let wNum := wOuter * (fact8 r0 * fact8 r1 * fact8 c0 * fact8 c1)
  if r2 == 0 then accM1R3 pow wNum pm r0 r1 r3 c0 c1 c2 c3 acc
  else
    let acc := if c0 > 0 then accM1R3 pow wNum (pm + sh20) r0 r1 r3 (c0 - 1) c1 c2 c3 acc else acc
    let acc := if c1 > 0 then accM1R3 pow wNum (pm + sh21) r0 r1 r3 c0 (c1 - 1) c2 c3 acc else acc
    let acc := if c2 > 0 then accM1R3 pow wNum (pm + sh22) r0 r1 r3 c0 c1 (c2 - 1) c3 acc else acc
    if c3 > 0 then accM1R3 pow wNum (pm + sh23) r0 r1 r3 c0 c1 c2 (c3 - 1) acc else acc

-- Direct accumulator for M0 -> M1 (ZERO List allocation!)
def accM0Step2 (pow : Pow33) (wPref num0 pmBase c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : Nat) (acc : Vec8) : Vec8 :=
  let pm := pmBase + c0 * sh00 + c2 * sh02 + c3 * sh03
  let w0 := wPref * (num0 / fact8 c0)
  accM1 pow w0 pm r0' r1' r2' r3' c0' c1' c2' c3' acc

def accM0Step3 (pow : Pow33) (wPref num0 pmBase r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : Nat) (acc : Vec8) : Vec8 :=
  if r3 == 0 then accM0Step2 pow wPref num0 pmBase c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc
  else
    let acc := if c0 > 0 then accM0Step2 pow wPref num0 (pmBase + sh30) (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    let acc := if c2 > 0 then accM0Step2 pow wPref num0 (pmBase + sh32) c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    if c3 > 0 then accM0Step2 pow wPref num0 (pmBase + sh33) c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3' acc else acc

def accM0M1 (pow : Pow33) (wPref base r0 r2 r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : Nat) (acc : Vec8) : Vec8 :=
  let num0 := fact8 r0 * fact8 c0
  if r2 == 0 then accM0Step3 pow wPref num0 base r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc
  else
    let acc := if c0 > 0 then accM0Step3 pow wPref num0 (base + sh20) r3 (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    let acc := if c2 > 0 then accM0Step3 pow wPref num0 (base + sh22) r3 c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    if c3 > 0 then accM0Step3 pow wPref num0 (base + sh23) r3 c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3' acc else acc

def find1 (a0 a1 a2 _a3 : Nat) : Nat :=
  if a0 == 1 then 0 else if a1 == 1 then 1 else if a2 == 1 then 2 else 3

def mulOneDPQ (pow : Pow33) (base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
    dp2 dp3 dq2 dq3 : Nat) (acc : Vec8) : Vec8 :=
  if dp2 > o0_2 || dp3 > o0_3 || dp2 + dp3 > rem_p then acc else
  let dp0 := rem_p - dp2 - dp3
  if dp0 > o0_0 then acc else
  if dq2 > i0_2 || dq3 > i0_3 || dq2 + dq3 > rem_q then acc else
  let dq0 := rem_q - dq2 - dq3
  if dq0 > i0_0 then acc else
  let w_p := fact8 rem_p * comb8 o0_0 dp0
  let w_q := fact8 rem_q * comb8 i0_0 dq0
  accM0M1 pow (w_loop * w_p * w_q) base
    (o0_0 - dp0) (o0_2 - dp2) (o0_3 - dp3) (i0_0 - dq0) (i0_2 - dq2) (i0_3 - dq3)
    (o1_0 + dp0) o1_1 (o1_2 + dp2) (o1_3 + dp3) (i1_0 + dq0) i1_1 (i1_2 + dq2) (i1_3 + dq3)
    acc

def mulLoopR (pow : Pow33) (base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 : Nat)
    : Nat → Nat → Vec8 → Vec8
  | 0, _, acc => acc
  | fuel + 1, r, acc =>
    let w_loop := comb8 p r * comb8 q r * fact8 r * falling (d + k1 - 1) (e + r)
    let rp := p - r; let rq := q - r
    let f := mulOneDPQ pow base w_loop rp rq o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
    let acc := f 0 0 0 0 acc
    let acc := if i0_3 > 0 then f 0 0 0 1 acc else acc
    let acc := if i0_2 > 0 then f 0 0 1 0 acc else acc
    let acc := if i0_2 > 0 && i0_3 > 0 then f 0 0 1 1 acc else acc
    let acc := if o0_3 > 0 then
      let a := f 0 1 0 0 acc
      let a := if i0_3 > 0 then f 0 1 0 1 a else a
      let a := if i0_2 > 0 then f 0 1 1 0 a else a
      if i0_2 > 0 && i0_3 > 0 then f 0 1 1 1 a else a
    else acc
    let acc := if o0_2 > 0 then
      let a := f 1 0 0 0 acc
      let a := if i0_3 > 0 then f 1 0 0 1 a else a
      let a := if i0_2 > 0 then f 1 0 1 0 a else a
      if i0_2 > 0 && i0_3 > 0 then f 1 0 1 1 a else a
    else acc
    let acc := if o0_2 > 0 && o0_3 > 0 then
      let a := f 1 1 0 0 acc
      let a := if i0_3 > 0 then f 1 1 0 1 a else a
      let a := if i0_2 > 0 then f 1 1 1 0 a else a
      if i0_2 > 0 && i0_3 > 0 then f 1 1 1 1 a else a
    else acc
    mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 fuel (r + 1) acc

def mulClosedFormVec (pow : Pow33) (A B : Mat4) (d : Nat) : Vec8 :=
  let b0 := A.m01 * sh10 + A.m21 * sh12 + A.m31 * sh13 +
            B.m10 * sh01 + B.m12 * sh21 + B.m13 * sh31
  let i0_0 := A.m00; let i0_2 := A.m20; let i0_3 := A.m30
  let o0_0 := B.m00; let o0_2 := B.m02; let o0_3 := B.m03
  let p := A.m10; let q := B.m01
  let u2 := find1 A.m02 A.m12 A.m22 A.m32
  let v2 := find1 B.m20 B.m21 B.m22 B.m23
  let u3 := find1 A.m03 A.m13 A.m23 A.m33
  let v3 := find1 B.m30 B.m31 B.m32 B.m33
  let e := (if u2 == 1 && v2 == 1 then 1 else 0) + (if u3 == 1 && v3 == 1 then 1 else 0)
  let o1_0 := (if u2 == 1 && v2 == 0 then 1 else 0) + (if u3 == 1 && v3 == 0 then 1 else 0)
  let o1_1 := A.m11
  let o1_2 := (if u2 == 1 && v2 == 2 then 1 else 0) + (if u3 == 1 && v3 == 2 then 1 else 0)
  let o1_3 := (if u2 == 1 && v2 == 3 then 1 else 0) + (if u3 == 1 && v3 == 3 then 1 else 0)
  let i1_0 := (if v2 == 1 && u2 == 0 then 1 else 0) + (if v3 == 1 && u3 == 0 then 1 else 0)
  let i1_1 := B.m11
  let i1_2 := (if v2 == 1 && u2 == 2 then 1 else 0) + (if v3 == 1 && u3 == 2 then 1 else 0)
  let i1_3 := (if v2 == 1 && u2 == 3 then 1 else 0) + (if v3 == 1 && u3 == 3 then 1 else 0)
  let b1 := if u2 != 1 && v2 != 1 then b0 + pow16Fast (4 * u2 + v2) else b0
  let base := if u3 != 1 && v3 != 1 then b1 + pow16Fast (4 * u3 + v3) else b1
  let k1 := o1_0 + o1_1 + o1_2 + o1_3 + p + e
  let rmax := Nat.min p q
  mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (rmax + 1) 0 Vec8.zero

def mats8 : List Mat4 :=
  [⟨0, 6, 1, 1, 6, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 6, 1, 1, 7, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 6, 1, 1, 7, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 6, 1, 1, 8, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 7, 0, 1, 6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 7, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 7, 0, 1, 7, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 7, 0, 1, 7, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 7, 0, 1, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 7, 0, 1, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨0, 7, 0, 1, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨0, 7, 1, 0, 6, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 7, 1, 0, 7, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 7, 1, 0, 7, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 7, 1, 0, 7, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨0, 7, 1, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 7, 1, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 7, 1, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨0, 8, 0, 0, 6, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 8, 0, 0, 7, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩] ++ [⟨0, 8, 0, 0, 7, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 8, 0, 0, 7, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨0, 8, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨1, 5, 1, 1, 5, 3, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 5, 1, 1, 6, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨1, 5, 1, 1, 6, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 5, 1, 1, 7, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨1, 6, 0, 1, 5, 2, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 6, 0, 1, 6, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨1, 6, 0, 1, 6, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 6, 0, 1, 6, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 6, 0, 1, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 6, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨1, 6, 0, 1, 7, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨1, 6, 0, 1, 7, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨1, 6, 1, 0, 5, 2, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 6, 1, 0, 6, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨1, 6, 1, 0, 6, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩] ++ [⟨1, 6, 1, 0, 6, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 6, 1, 0, 6, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 6, 1, 0, 7, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨1, 6, 1, 0, 7, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 6, 1, 0, 7, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨1, 7, 0, 0, 5, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 7, 0, 0, 6, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨1, 7, 0, 0, 6, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 7, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 7, 0, 0, 6, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 7, 0, 0, 6, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 7, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 7, 0, 0, 7, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨1, 7, 0, 0, 7, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨1, 7, 0, 0, 7, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 7, 0, 0, 7, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨1, 7, 0, 0, 7, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨1, 7, 0, 0, 7, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨2, 4, 1, 1, 4, 4, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨2, 4, 1, 1, 5, 3, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩] ++ [⟨2, 4, 1, 1, 5, 3, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨2, 4, 1, 1, 6, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨2, 5, 0, 1, 4, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨2, 5, 0, 1, 5, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨2, 5, 0, 1, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨2, 5, 0, 1, 5, 3, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨2, 5, 0, 1, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨2, 5, 0, 1, 6, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨2, 5, 0, 1, 6, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨2, 5, 0, 1, 6, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨2, 5, 1, 0, 4, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨2, 5, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨2, 5, 1, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨2, 5, 1, 0, 5, 3, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨2, 5, 1, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨2, 5, 1, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨2, 5, 1, 0, 6, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨2, 5, 1, 0, 6, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨2, 6, 0, 0, 4, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨2, 6, 0, 0, 5, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩] ++ [⟨2, 6, 0, 0, 5, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨2, 6, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨2, 6, 0, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨2, 6, 0, 0, 5, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨2, 6, 0, 0, 5, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨2, 6, 0, 0, 6, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨2, 6, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨2, 6, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨2, 6, 0, 0, 6, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨2, 6, 0, 0, 6, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨2, 6, 0, 0, 6, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨2, 6, 0, 0, 6, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨3, 3, 1, 1, 3, 5, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨3, 3, 1, 1, 4, 4, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨3, 3, 1, 1, 4, 4, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨3, 3, 1, 1, 5, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨3, 4, 0, 1, 3, 4, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨3, 4, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨3, 4, 0, 1, 4, 3, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨3, 4, 0, 1, 4, 4, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩] ++ [⟨3, 4, 0, 1, 4, 4, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨3, 4, 0, 1, 5, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨3, 4, 0, 1, 5, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨3, 4, 0, 1, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨3, 4, 1, 0, 3, 4, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨3, 4, 1, 0, 4, 3, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨3, 4, 1, 0, 4, 3, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨3, 4, 1, 0, 4, 4, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨3, 4, 1, 0, 4, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨3, 4, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨3, 4, 1, 0, 5, 3, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨3, 4, 1, 0, 5, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨3, 5, 0, 0, 3, 3, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨3, 5, 0, 0, 4, 2, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨3, 5, 0, 0, 4, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨3, 5, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨3, 5, 0, 0, 4, 3, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨3, 5, 0, 0, 4, 3, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨3, 5, 0, 0, 4, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨3, 5, 0, 0, 5, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩] ++ [⟨3, 5, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨3, 5, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨3, 5, 0, 0, 5, 2, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨3, 5, 0, 0, 5, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨3, 5, 0, 0, 5, 3, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨3, 5, 0, 0, 5, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨4, 2, 1, 1, 2, 6, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨4, 2, 1, 1, 3, 5, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨4, 2, 1, 1, 3, 5, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨4, 2, 1, 1, 4, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨4, 3, 0, 1, 2, 5, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨4, 3, 0, 1, 3, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨4, 3, 0, 1, 3, 4, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨4, 3, 0, 1, 3, 5, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨4, 3, 0, 1, 3, 5, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨4, 3, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨4, 3, 0, 1, 4, 4, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨4, 3, 0, 1, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨4, 3, 1, 0, 2, 5, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨4, 3, 1, 0, 3, 4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩] ++ [⟨4, 3, 1, 0, 3, 4, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨4, 3, 1, 0, 3, 5, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨4, 3, 1, 0, 3, 5, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨4, 3, 1, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨4, 3, 1, 0, 4, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨4, 3, 1, 0, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨4, 4, 0, 0, 2, 4, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨4, 4, 0, 0, 3, 3, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨4, 4, 0, 0, 3, 3, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨4, 4, 0, 0, 3, 4, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨4, 4, 0, 0, 3, 4, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨4, 4, 0, 0, 3, 4, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨4, 4, 0, 0, 3, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨4, 4, 0, 0, 4, 2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨4, 4, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨4, 4, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨4, 4, 0, 0, 4, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨4, 4, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩] ++ [⟨5, 1, 1, 1, 1, 7, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨5, 1, 1, 1, 2, 6, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨5, 1, 1, 1, 2, 6, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨5, 1, 1, 1, 3, 5, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨5, 2, 0, 1, 1, 6, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨5, 2, 0, 1, 2, 5, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨5, 2, 0, 1, 2, 5, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨5, 2, 0, 1, 2, 6, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨5, 2, 0, 1, 2, 6, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨5, 2, 0, 1, 3, 4, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨5, 2, 0, 1, 3, 5, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨5, 2, 0, 1, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨5, 2, 1, 0, 1, 6, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨5, 2, 1, 0, 2, 5, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨5, 2, 1, 0, 2, 5, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨5, 2, 1, 0, 2, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨5, 2, 1, 0, 2, 6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨5, 2, 1, 0, 3, 4, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨5, 2, 1, 0, 3, 5, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨5, 2, 1, 0, 3, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩] ++ [⟨5, 3, 0, 0, 1, 5, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨5, 3, 0, 0, 2, 4, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨5, 3, 0, 0, 2, 4, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨5, 3, 0, 0, 2, 5, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨5, 3, 0, 0, 2, 5, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨5, 3, 0, 0, 2, 5, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨5, 3, 0, 0, 2, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨5, 3, 0, 0, 3, 3, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨5, 3, 0, 0, 3, 4, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨5, 3, 0, 0, 3, 4, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨5, 3, 0, 0, 3, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨5, 3, 0, 0, 3, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨5, 3, 0, 0, 3, 5, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨5, 3, 0, 0, 3, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨6, 0, 1, 1, 0, 8, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨6, 0, 1, 1, 1, 7, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨6, 0, 1, 1, 1, 7, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨6, 0, 1, 1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨6, 1, 0, 1, 0, 7, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨6, 1, 0, 1, 1, 6, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩] ++ [⟨6, 1, 0, 1, 1, 6, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨6, 1, 0, 1, 1, 7, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨6, 1, 0, 1, 1, 7, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨6, 1, 0, 1, 2, 5, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨6, 1, 0, 1, 2, 6, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨6, 1, 0, 1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨6, 1, 1, 0, 0, 7, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨6, 1, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨6, 1, 1, 0, 1, 6, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨6, 1, 1, 0, 1, 7, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨6, 1, 1, 0, 1, 7, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨6, 1, 1, 0, 2, 5, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨6, 1, 1, 0, 2, 6, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨6, 1, 1, 0, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨6, 2, 0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨6, 2, 0, 0, 1, 5, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨6, 2, 0, 0, 1, 5, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨6, 2, 0, 0, 1, 6, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨6, 2, 0, 0, 1, 6, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨6, 2, 0, 0, 1, 6, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩] ++ [⟨6, 2, 0, 0, 1, 6, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨6, 2, 0, 0, 2, 4, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨6, 2, 0, 0, 2, 5, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨6, 2, 0, 0, 2, 5, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨6, 2, 0, 0, 2, 5, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨6, 2, 0, 0, 2, 5, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨6, 2, 0, 0, 2, 6, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨6, 2, 0, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨7, 0, 0, 1, 0, 7, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨7, 0, 0, 1, 0, 7, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨7, 0, 0, 1, 0, 8, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨7, 0, 0, 1, 0, 8, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨7, 0, 0, 1, 1, 6, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨7, 0, 0, 1, 1, 7, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨7, 0, 0, 1, 1, 7, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨7, 0, 1, 0, 0, 7, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨7, 0, 1, 0, 0, 7, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨7, 0, 1, 0, 0, 8, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨7, 0, 1, 0, 0, 8, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨7, 0, 1, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩] ++ [⟨7, 0, 1, 0, 1, 7, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨7, 0, 1, 0, 1, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨7, 1, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0⟩, ⟨7, 1, 0, 0, 0, 6, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0⟩, ⟨7, 1, 0, 0, 0, 7, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0⟩, ⟨7, 1, 0, 0, 0, 7, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨7, 1, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨7, 1, 0, 0, 0, 7, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1⟩, ⟨7, 1, 0, 0, 1, 5, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨7, 1, 0, 0, 1, 6, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨7, 1, 0, 0, 1, 6, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨7, 1, 0, 0, 1, 6, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨7, 1, 0, 0, 1, 6, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩, ⟨7, 1, 0, 0, 1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨7, 1, 0, 0, 1, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩, ⟨8, 0, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨8, 0, 0, 0, 0, 7, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0⟩, ⟨8, 0, 0, 0, 0, 7, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0⟩, ⟨8, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩, ⟨8, 0, 0, 0, 0, 7, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩] ++ [⟨8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0⟩, ⟨8, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩]

def checkRowVec (pow : Pow33) (A : Mat4) : List Mat4 → List Nat → Bool
  | B :: bs, p :: ps => (mulClosedFormVec pow A B 4 == unpackToVec8 pow 130 p Vec8.zero) && checkRowVec pow A bs ps
  | [], [] => true
  | _, _ => false

end Entanglement.LowDimK8

